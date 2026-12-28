import IACApprox
import IACTransfer
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}
open KY
variable {A : ℝ} {D : Dual n → ℝ}

/-- Sharp weighted L¹ cost of the approximation error on the limiting contact stratum. -/
theorem contact_budget {E : Dir n → ℝ} [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hx : x∈K) (hZ : Tendsto Z atTop (𝓝 x)) (hc : Continuous D)
    (hf : Integrable F (σ n)) (he : MemLp E 2 (σ n)) (he₀ : ∀ᵐ ω ∂σ n, 0≤E ω)
    (hsign : ∀ᵐ ω ∂σ n, nu K 0 ω x=1 → F ω ≤ field K D ω+E ω)
    (hv : Tendsto (fun j => ∫ ω, violation (S j) (Z j) (d j) F ω ∂σ n)
      atTop (𝓝 0)) :
    ∀ e>0, ∀ᶠ j in atTop, volume.real
      (adjoin (cut (S j) (d j) D) (Z j) \ cut (S j) (d j) D)/d j < (∫ ω, power K ω*E ω ∂σ n)+e := by
  have hviol := transfer hk hi hs hS hd ht hx hZ hc hf (he.integrable (by norm_num)) he₀ hsign hv
  intro e he'
  obtain ⟨A,ha,hl⟩ := eventual_control hk hi hs hS ht hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp hl
  let l := fun i : ℕ => i+N
  have hm : StrictMono l := fun _ _ h => Nat.add_lt_add_right h N
  have h := fun i => hN (l i) (Nat.le_add_left _ _)
  have hu := perturbed_budget (S:=S ∘ l) (d:=d ∘ l) (Z:=Z ∘ l) hn hk hi (fun j => hs _)
    (fun j => (h j).1) ((show Tendsto _ _ _ from hS).comp hm.tendsto_atTop) (fun j => hd _)
    (ht.comp hm.tendsto_atTop) hx (hZ.comp hm.tendsto_atTop) ha (fun j => (h j).2.1)
    hc (fun j => (h j).2.2) he he₀ (hviol.comp hm.tendsto_atTop) e he'
  obtain ⟨m,hm'⟩ := eventually_atTop.mp hu
  refine eventually_atTop.mpr ⟨m+N,fun j hj => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  simpa only [Function.comp_apply,l,add_right_comm] using hm' (m+k) (Nat.le_add_right _ _)

end Planar.IAC
