import PXSplit
import PXChord

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}

/-- The entire body is the convex hull of the two vertical faces,
written as two affine graphs. -/
def trapezoid (S : KG.Profile A) :=
  EqOn S.hi (chord S.hi) (Icc 0 1) ∧ EqOn S.lo (chord S.lo) (Icc 0 1)

theorem area_control (S : KG.Profile A) (hv : volume.real A = 1) (hw : S.width*d=2*p) (hd : 0<d) :
    p*(size S 0+size S 1) ≤ d ∧
    (p*(size S 0+size S 1) = d ↔ trapezoid S) := by
  have h₁ := concave_lower S.concaveHi S.intHi
  have h₂ := concave_lower S.concaveLo S.intLo
  have hc := S.area.trans hv
  rw [integral_add S.intHi S.intLo] at hc
  have hi : (∫ t in Icc (0:ℝ) 1, S.hi t)+(∫ t in Icc (0:ℝ) 1, S.lo t) = 1/S.width :=
    (eq_div_iff S.pos.ne').mpr hc
  have hp : 0< S.width := S.pos
  have hp' : 0 < 2*p := hw ▸ mul_pos hp hd
  have h : d = 2*p*((∫ t in Icc (0:ℝ) 1, S.hi t)+(∫ t in Icc (0:ℝ) 1, S.lo t)) := by
    rw [hi,← hw]
    field_simp
  rw [show p*(size S 0+size S 1) =
    2*p*((S.hi 0+S.hi 1)/2+(S.lo 0+S.lo 1)/2) by unfold size;ring,h]
  refine ⟨mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hp'.le,?_⟩
  rw [mul_right_inj' hp'.ne']
  constructor
  · intro he
    exact ⟨concave_eq S.concaveHi S.intHi (by linarith only [h₁,h₂,he]),
      concave_eq S.concaveLo S.intLo (by linarith only [h₁,h₂,he])⟩
  rintro ⟨hhi,hlo⟩
  rw [setIntegral_congr_fun measurableSet_Icc hhi,setIntegral_congr_fun measurableSet_Icc hlo,
    chord_integral,chord_integral]

end Planar.PX
