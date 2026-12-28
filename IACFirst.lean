import IACUniform
import IACSpatialPower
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

/-- A pure normal correction and its convex extension to the vertex. -/
theorem first_step [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hx : x∈K) (hZ : Tendsto Z atTop (𝓝 x)) (hc : Continuous D) :
    let T := fun j => cut (S j) (d j) D
    let P := fun j => adjoin (T j) (Z j)
    (∀ᶠ j in atTop, PR.Solid (T j) ∧ 0∈interior (T j) ∧ PR.Solid (P j) ∧ Z j∈P j) ∧
    Near K T ∧ Near K P ∧
    Tendsto (fun j => ∫ ω, |(radial (T j) ω-radial (S j) ω)/d j-
      radial K ω*field K D ω| ∂σ n) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ ω, |(power (T j) ω-power (S j) ω)/d j-
      (n:ℝ)*power K ω*field K D ω| ∂σ n) atTop (𝓝 0) := by
  obtain ⟨A,ha,hl⟩ := eventual_control hk hi hs hS ht hc
  refine ⟨?_,?_⟩
  · filter_upwards [hl] with j hj
    obtain ⟨hh,hw,_⟩ := realize (hs j) hj.1 (hd j) ha hj.2.1 hc hj.2.2
    exact ⟨hh,hw,solid hh _,right _ _⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hl
  let l := fun i : ℕ => i+N
  have hm : StrictMono l := fun _ _ h => Nat.add_lt_add_right h N
  have h := fun i => hN (l i) (Nat.le_add_left _ _)
  have hS₁ : Near K (S ∘ l) := (show Tendsto _ _ _ from hS).comp hm.tendsto_atTop
  have hs₁ := fun j => hs (l j)
  have hz := fun j => (h j).1
  have hd' := fun j => hd (l j)
  have ht' := ht.comp hm.tendsto_atTop
  choose hh hw hp using fun j => realize (hs₁ j) (hz j) (hd' j) ha (h j).2.1 hc (h j).2.2
  have hT := cut_near hk hs₁ hz hS₁ hd' ht' ha (fun j => (h j).2.1) (fun j => (h j).2.2)
  have hp' : ∀ j, LY.Perturb (chart (hs₁ j) (hz j)) (chart (hh j) (hw j))
      A (d (l j)) (fun p y => D p*(fun _ : Space n => (1:ℝ)) (y-Z (l j))) := by
    simpa only [mul_one] using hp
  have hZ' := hZ.comp hm.tendsto_atTop
  refine ⟨?_,?_,?_,?_⟩
  · unfold OQ.Near
    rw [← tendsto_add_atTop_iff_nat N]
    exact hT
  · unfold OQ.Near
    rw [← tendsto_add_atTop_iff_nat N]
    exact near_upper hk hh hx hT hZ'
  · rw [← tendsto_add_atTop_iff_nat N]
    simpa only [spatial_field,field,mul_one] using spatial_radial hk hi hs₁ hz hh hw hS₁ hd'
      ht' ha hZ' hc (show Continuous (fun _ : Space n => (1:ℝ)) from continuous_const) hp'
  rw [← tendsto_add_atTop_iff_nat N]
  simpa only [spatial_field,field,mul_one] using spatial_power hn hk hi hs₁ hz hh hw hS₁
    hT hd' ht' ha hZ' hc (show Continuous (fun _ : Space n => (1:ℝ)) from continuous_const) hp'

end Planar.IAC
