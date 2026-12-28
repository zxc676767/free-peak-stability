import FSCap
import FSParts

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

def bias (s : ℝ) (R : ℝ → ℝ) := ((1+s)+1)*raw s R 0-(1+s)*raw s R 1
def cost (s : ℝ) (R : ℝ → ℝ) := 2*((1+s)+1)*raw s R 1-2*raw s R 0-(1+s)*raw s R 2

theorem linid (hs : 0 < 1+s) : ((1+s)+1)*lin s 0-(1+s)*lin s 1 = 0 ∧
    2*((1+s)+1)*lin s 1-2*lin s 0-(1+s)*lin s 2 = 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := lin_values hs
  rw [h₀,h₁,h₂]
  constructor <;> field_simp <;> ring

variable (h : Mix s R α β A) (hs : 0 < 1+s)
include h hs

theorem Mix.mass :
    IntegrableOn (fun u => (1-Real.exp (-((1+s)*A u)))/(1+s)) I ∧
    raw s R 0 = α+β/(1+s)+∫ u in I, (1-Real.exp (-((1+s)*A u)))/(1+s) := by
  simpa only [cap0 hs (h.nn _),(lin_values hs).1,Nat.factorial_zero,Nat.cast_one,mul_one,
    ← mul_div_assoc] using h.swap hs (Nat.zero_le 2)

theorem Mix.bias :
    IntegrableOn (fun u => A u*Real.exp (-((1+s)*A u))) I ∧
    FS.bias s R = α+∫ u in I, A u*Real.exp (-((1+s)*A u)) := by
  obtain ⟨h₀,e₀⟩ := h.swap hs (Nat.zero_le 2)
  obtain ⟨h₁,e₁⟩ := h.swap hs (by decide : 1 ≤ 2)
  simp_rw [← (cap_values hs (h.nn _)).1]
  refine ⟨(h₀.const_mul _).sub (h₁.const_mul _),?_⟩
  rw [FS.bias,e₀,e₁,integral_sub (h₀.const_mul _) (h₁.const_mul _),integral_const_mul,
    integral_const_mul]
  norm_num [Nat.factorial]
  linear_combination β * (linid hs).1

theorem Mix.cost :
    IntegrableOn (fun u => Real.exp (-((1+s)*A u))*(A u)^2) I ∧
    FS.cost s R = ∫ u in I, Real.exp (-((1+s)*A u))*(A u)^2 := by
  obtain ⟨h₀,e₀⟩ := h.swap hs (Nat.zero_le 2)
  obtain ⟨h₁,e₁⟩ := h.swap hs (by decide : 1 ≤ 2)
  obtain ⟨h₂,e₂⟩ := h.swap hs le_rfl
  simp_rw [← (cap_values hs (h.nn _)).2]
  have h₃ : IntegrableOn (fun u => 2*((1+s)+1)*cap s (A u) 1-2*cap s (A u) 0) I :=
    (h₁.const_mul _).sub (h₀.const_mul _)
  refine ⟨h₃.sub (h₂.const_mul _),?_⟩
  rw [FS.cost,e₀,e₁,e₂,integral_sub h₃ (h₂.const_mul _),
    integral_sub (h₁.const_mul _) (h₀.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul]
  norm_num [Nat.factorial]
  linear_combination β * (linid hs).2

end Planar.FS
