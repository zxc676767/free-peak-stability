import FSOCapLaw
import FOCoord

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FSO
open FO Dimension ND BP BL Ref
variable {f g : Space 1 → ℝ} {x z : Space 1} {s m a b c u v t y : ℝ}
theorem fitted (hs : 0 < 1+s) (hm : 0 < m) (z : Space 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : a+b+(u+v)/(1+s)=1) (h : 0 < u+v) :
    ∃ g : Space 1 → ℝ, Law s g ∧ ProfileOf g (BP.high s ((a+b)/(u+v))) ∧ M g = m ∧
      ∀ y > 0, level g y = band z m (a+u*T s y) (b+v*T s y) := by
  let K := band 0 m u v
  let c := (a+b)/(u+v)
  let z' := point (X z-a/m+u/m*c)
  have hc : 0 ≤ c := div_nonneg (add_nonneg ha hb) h.le
  have hK : PR.Solid K := by
    apply box_solid
    rw [map_zero,zero_sub,zero_add,neg_lt_iff_pos_add,← add_div]
    exact div_pos (by linarith only [h]) hm
  have h₀ : 0 ∈ K := by
    change X 0-u/m ≤ X 0 ∧ X 0 ≤ X 0+v/m
    exact ⟨sub_le_self _ (by positivity),le_add_of_nonneg_right (by positivity)⟩
  have hc' : (u+v)*c = a+b := mul_div_cancel₀ _ h.ne'
  have hvol : m*volume.real K*(c+1/(1+s))=1 := by
    unfold K
    rw [band_vol _ hm hu hv]
    rw [mul_add,hc',← mul_div_assoc,mul_one];exact ht
  obtain ⟨hg,hM,hp,he⟩ := cap_law hs hm hc hK h₀ hvol z'
  refine ⟨_,hg,hp,hM,fun y hy => ?_⟩
  rw [he y hy]
  unfold K band z'
  rw [box_shell (add_pos_of_pos_of_nonneg (T_pos s hy) hc),map_zero,X_point]
  apply congrArg₂ box
  · ring
  linear_combination (1/m)*hc'

end Planar.FSO
