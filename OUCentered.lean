import OUMotion
import OUVolume
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OU
open Dimension NI ND NP NJ OQ ON
variable {n m : ℕ} {A B K D : Set (Space n)} {p : Dual n}
  {X Y Z W : Set (Space (m+2))} {x t a b τ r c : ℝ}
variable {s u : ℝ}
open ND Ref

theorem centered_laws (hx : PR.Solid X) (hy : PR.Solid Y)
    (hx' : 0∈X) (hy' : 0∈Y) (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∃ f : ℝ → Space (m+2) → ℝ, ∀ᶠ τ in 𝓝[>] (0:ℝ), Law s (f τ) ∧
      ∀ y≥0, level (f τ) y=T s y • X+τ • Y := by
  obtain ⟨M,hK,hD,hB⟩ := full_motion hx hy hx' hy'
  obtain ⟨P,hP,h₀,he⟩ := positive_polynomial hx hy
  have hspec : M.Spectrum P := by
    refine ⟨hP,?_,?_⟩
    · rw [Motion.V₀,hK,h₀]
    intro t ht
    rw [he t ht.le,positive_volume hx hy ht,M.hf t ht,hK,hD]
  refine ⟨M.lawFn s,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,hspec.laws hs] with τ hτ hh
  refine ⟨hh.1,fun y hy' => ?_⟩
  rw [hh.2.2 y hy']
  apply hB τ hτ
  rcases hy'.eq_or_lt with he|hp
  · rw [←he,T_zero]
  exact (T_pos s hp).le

end Planar.OU