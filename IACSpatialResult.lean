import IACSpatialControl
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
variable {R : ℝ} {g : Space n → ℝ}

/-- True spatial correction with a freely moving, possibly boundary, vertex.
All assertions are on the untrimmed sequence. -/
theorem spatial_result [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ᶠ j in atTop, PR.Solid (S j)) (hS : Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hZ : Tendsto Z atTop (𝓝 x)) (hm : ∀ᶠ j in atTop, Z j∈S j)
    (hc : Continuous D) (hnD : ∀ p, D p≤0)
    (hgc : Continuous g) (hg : ∀ y, 0≤g y) (hg' : ConvexOn ℝ univ g) (h₀ : g 0=0) :
    let U := fun j => spatial (S j) (Z j) (d j) D g
    (∀ᶠ j in atTop, PR.Solid (U j) ∧ 0∈interior (U j) ∧ Z j∈U j) ∧
    Near K U ∧
    Tendsto (fun j => ∫ ω, |(radial (U j) ω-radial (S j) ω)/d j-
      radial K ω*spatial_field K x D g ω| ∂σ n) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ ω, |(power (U j) ω-power (S j) ω)/d j-
      (n:ℝ)*power K ω*spatial_field K x D g ω| ∂σ n) atTop (𝓝 0) := by
  let S' := fun j => if PR.Solid (S j) then S j else K
  have hs' : ∀ j, PR.Solid (S' j) := by
    intro j
    unfold S'
    split
    · assumption
    exact hk
  have he : ∀ᶠ j in atTop, S' j=S j := hs.mono fun j hj => if_pos hj
  have hS' : Near K S' := by
    refine Tendsto.congr' ?_ hS
    filter_upwards [he] with j hj
    rw [hj]
  obtain ⟨R,hR,A,hA,hb⟩ := spatial_control hk hi hs' hS' ht hZ hc hgc
  have hl : ∀ᶠ j in atTop, PR.Solid (S j) ∧ 0∈interior (S j) ∧ d j*A<1/2 ∧
      S j ⊆ closedBall 0 (R/3) ∧
      ∀ p∈bodyPolar (S j), ∀ y∈closedBall 0 R, |D p*g (y-Z j)|≤A := by
    filter_upwards [hs,he,hb] with j hj hj' hb'
    rw [hj'] at hb'
    exact ⟨hj,hb'⟩
  refine ⟨?_,?_⟩
  · filter_upwards [hl,hm] with j hj hm'
    obtain ⟨hs₁,hz,hsmall,hu,hb'⟩ := hj
    obtain ⟨hh,hw,_⟩ := spatial_realize hs₁ hz (hd j) hA hsmall hR hu hc hnD hgc hg hg' hb'
    exact ⟨hh,hw,spatial_mem hm' h₀ D _⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hl
  let l := fun i : ℕ => i+N
  have hmon : StrictMono l := fun _ _ h => Nat.add_lt_add_right h N
  have h := fun i => hN (l i) (Nat.le_add_left _ _)
  have hS₁ : Near K (S ∘ l) := (show Tendsto _ _ _ from hS).comp hmon.tendsto_atTop
  have hs₁ := fun j => (h j).1
  have hz := fun j => (h j).2.1
  have hd' := fun j => hd (l j)
  have ht' := ht.comp hmon.tendsto_atTop
  have hZ' := hZ.comp hmon.tendsto_atTop
  choose hh hw hp using fun j => spatial_realize (hs₁ j) (hz j) (hd' j) hA (h j).2.2.1 hR
    (h j).2.2.2.1 hc hnD hgc hg hg' (h j).2.2.2.2
  have hU := spatial_near (Z:=Z ∘ l) hk hs₁ hz hS₁ hd' ht' hA (fun j => (h j).2.2.1)
    hR (fun j => (h j).2.2.2.1) hnD hg (fun j => (h j).2.2.2.2)
  refine ⟨?_,?_,?_⟩
  · unfold OQ.Near
    rw [← tendsto_add_atTop_iff_nat N]
    exact hU
  · rw [← tendsto_add_atTop_iff_nat N]
    exact spatial_radial hk hi hs₁ hz hh hw hS₁ hd' ht' hA hZ' hc hgc hp
  rw [← tendsto_add_atTop_iff_nat N]
  exact spatial_power hn hk hi hs₁ hz hh hw hS₁ hU hd' ht' hA hZ' hc hgc hp

end Planar.IAC
