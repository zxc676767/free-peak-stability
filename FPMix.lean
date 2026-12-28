import FPMom
import FHBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FP
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}

structure Mix (R : ℝ → ℝ) (α β : ℝ) (A : ℝ → ℝ) : Prop where
  adm : MT.Adm I R
  na : 0 ≤ α
  nb : 0 ≤ β
  meas : Measurable A
  nn : ∀ t, 0 ≤ A t
  rep : MT.Parts I R α β A

theorem mixture (hr : MT.Adm I R) : ∃ α β A, Mix R α β A := by
  obtain ⟨α,β,A,hα,hβ,hm,hn,he⟩ := hr.represent dom
  exact ⟨α,β,A,hr,hα,hβ,hm,fun t => (hn t).elim (fun h => h.ge) (fun h => (show 0 < A t from h).le),he⟩

variable (h : Mix R α β A)
include h

theorem Mix.raw (n : ℕ) :
    IntegrableOn (fun u => cap n (A u)) I ∧
    FP.raw R n = α*n.factorial + β*(n+1).factorial + ∫ u in I, cap n (A u) := by
  obtain ⟨hi,he⟩ := MT.parts_swap dom h.adm (HD.w_cont n).continuousOn
    (weighted n) h.na h.nb h.meas h.nn h.rep
  simp_rw [w_next,HD.w_total] at he
  exact ⟨hi,he⟩

theorem Mix.mass :
    IntegrableOn (fun u => 1-Real.exp (-A u)) I ∧
    FP.raw R 0 = α+β+∫ u in I, 1-Real.exp (-A u) := by
  have hv := h.raw 0
  simpa only [(cap_values (h.nn _)).1,Nat.factorial_zero,zero_add,Nat.factorial_one,
    Nat.cast_one,mul_one] using hv

theorem Mix.bias :
    IntegrableOn (fun u => A u*Real.exp (-A u)) I ∧
    FP.bias R = α+∫ u in I, A u*Real.exp (-A u) := by
  obtain ⟨h₀,e₀⟩ := h.raw 0
  obtain ⟨h₁,e₁⟩ := h.raw 1
  simp_rw [← (cap_values (h.nn _)).2.1]
  refine ⟨(h₀.const_mul 2).sub h₁,?_⟩
  rw [FP.bias,e₀,e₁,integral_sub (h₀.const_mul 2) h₁,integral_const_mul]
  norm_num [Nat.factorial]
  ring

theorem Mix.cost :
    IntegrableOn (fun u => Real.exp (-A u)*(A u)^2) I ∧
    FP.cost R = ∫ u in I, Real.exp (-A u)*(A u)^2 := by
  obtain ⟨h₀,e₀⟩ := h.raw 0
  obtain ⟨h₁,e₁⟩ := h.raw 1
  obtain ⟨h₂,e₂⟩ := h.raw 2
  simp_rw [← (cap_values (h.nn _)).2.2]
  have h₃ : IntegrableOn (fun u => 4 * cap 1 (A u) - 2 * cap 0 (A u)) I := (h₁.const_mul 4).sub (h₀.const_mul 2)
  refine ⟨h₃.sub h₂,?_⟩
  rw [FP.cost,e₀,e₁,e₂,integral_sub h₃ h₂,integral_sub (h₁.const_mul 4) (h₀.const_mul 2),
    integral_const_mul,integral_const_mul]
  norm_num [Nat.factorial]
  ring

end Planar.FP
