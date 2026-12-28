import KDUnit
import KDDev
import KGTranslated

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KD
open KG KA
variable {A B : Set E}
variable (S : KG.Profile A) (T : KG.Profile B)

def upDiff := fun x => upper S S.width x - upper T (crossScale S T) x
def lowDiff := fun x => lower S S.width x - lower T (crossScale S T) x

theorem int_upDiff : Integrable (upDiff S T) μ :=
  (int_upper S _).sub (int_upper T _)

theorem int_lowDiff : Integrable (lowDiff S T) μ :=
  (int_lower S _).sub (int_lower T _)

theorem diff_mass (ha : volume.real A=1) (hb : volume.real B=1) :
    (∫ x, upDiff S T x ∂μ) + (∫ x, lowDiff S T x ∂μ) = 1-(dilation S T)^2 := by
  have hp := S.pos
  have hq := T.pos
  have h : (fun x => upDiff S T x + lowDiff S T x) =
      fun x => size S S.width x-size T (crossScale S T) x := by
    ext x
    unfold upDiff lowDiff size
    ring
  rw [← integral_add (int_upDiff S T) (int_lowDiff S T),h,
    integral_sub (int_size S _) (int_size T _),int_size_eq,int_size_eq,ha,hb,
    crossScale,dilation]
  field_simp
  ring

theorem compare_shift (z : ℝ) :
    volume.real (A \ ((fun p : E =>
      (S.left-dilation S T*T.left,z/S.width)+dilation S T • p) '' B)) ≤
    (∫ x, |upDiff S T x-z| ∂μ)+(∫ x, |lowDiff S T x-(-z)| ∂μ) := by
  have h₁ : Integrable (fun x => |upDiff S T x-z|) μ :=
    ((int_upDiff S T).sub (integrable_const _)).abs
  have h₂ : Integrable (fun x => |lowDiff S T x-(-z)|) μ :=
    ((int_lowDiff S T).sub (integrable_const _)).abs
  refine (KG.translated S T (z/S.width)).trans_eq ?_
  rw [← integral_add h₁ h₂,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hp := S.pos
  rw [mul_add,← abs_of_pos hp,← abs_mul,← abs_mul,abs_of_pos hp]
  apply congrArg₂ (·+·)
  · apply congrArg abs
    unfold upDiff upper crossScale dilation
    field_simp
    ring
  apply congrArg abs
  unfold lowDiff lower crossScale dilation
  field_simp
  ring

/-- Aligning the average upper graph leaves the lower graph with just
the area discrepancy after the horizontal matching dilation. -/
theorem volume_compare (ha : volume.real A=1) (hb : volume.real B=1) :
    ∃ z : E, volume.real (A \ ((fun p : E => z+dilation S T • p) '' B)) ≤
      dev (upDiff S T)+dev (lowDiff S T)+|(dilation S T)^2-1| := by
  let z := ∫ x, upDiff S T x ∂μ
  refine ⟨_,(compare_shift S T z).trans ?_⟩
  have he : |(∫ x, lowDiff S T x ∂μ)-(-z)| = |(dilation S T)^2-1| := by
    rw [sub_neg_eq_add,add_comm,diff_mass S T ha hb,abs_sub_comm]
  have h := translate_dev (int_lowDiff S T) (-z)
  rw [he] at h
  rw [add_assoc]
  exact add_le_add le_rfl h

end Planar.KD
