import HWExample
import HBLaw

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
/-- Coordinates are ordered z,y,x for slicing. -/
abbrev E := Space 3

def cut (u v w : ℝ) : Set E :=
  {q | q 0 ∈ Icc 0 w ∧ q 1 ∈ Icc 0 (v+b*q 0) ∧ q 2 ∈ Icc 0 (u+a*q 0+k*q 1)}

def splitE : E ≃ᵐ ℝ × ℝ × ℝ :=
  (EuclideanSpace.measurableEquiv (Fin 3)).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))

theorem split_apply (q : E) : splitE q = (q 0,q 1,q 2) := rfl

theorem split_mp : MeasurePreserving splitE := by
  have h := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  exact h.comp ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)))

theorem proj (i : Fin 3) : Continuous (fun q : E => q i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous

theorem closed (u v w : ℝ) : IsClosed (cut u v w) := by
  have hd (i : Fin 3) (f : E → ℝ) (hf : Continuous f) :
      IsClosed {q : E | q i ∈ Icc 0 (f q)} :=
    (isClosed_le continuous_const (proj i)).inter (isClosed_le (proj i) hf)
  exact (hd 0 (fun _ => w) continuous_const).inter
    ((hd 1 (fun q => v+b*q 0) (continuous_const.add (continuous_const.mul (proj 0)))).inter
      (hd 2 (fun q => u+a*q 0+k*q 1) ((continuous_const.add
        (continuous_const.mul (proj 0))).add (continuous_const.mul (proj 1)))))

theorem compact (u v w : ℝ) : IsCompact (cut u v w) := by
  let D := max w (max v (u+a*w+k*v))
  apply (HB.rect_compact (n:=3) (fun _ => 0) (fun _ => D)).of_isClosed_subset (closed ..)
  rintro q ⟨hz,hy,hx⟩ i
  have hy' : q 1 ≤ v := by
    have hb : b ≤ 0 := by norm_num [b]
    linarith only [hy.2,mul_nonpos_of_nonpos_of_nonneg hb hz.1]
  have hx' : q 2 ≤ u+a*w+k*v := by
    have ha : 0 ≤ a := by norm_num [a]
    have hk : 0 ≤ k := by norm_num [k]
    linarith only [hx.2,mul_le_mul_of_nonneg_left hz.2 ha,mul_le_mul_of_nonneg_left hy' hk]
  fin_cases i
  · exact ⟨hz.1,hz.2.trans (le_max_left _ _)⟩
  · exact ⟨hy.1,hy'.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  · exact ⟨hx.1,hx'.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

def region (u v w : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ∈ Icc 0 w ∧ q.2.1 ∈ Icc 0 (v+b*q.1) ∧ q.2.2 ∈ Icc 0 (u+a*q.1+k*q.2.1)}

theorem region_image (u v w : ℝ) : region u v w = splitE '' cut u v w := by
  rw [show cut u v w = splitE ⁻¹' region u v w from rfl, image_preimage_eq _ splitE.surjective]

theorem region_volume (u v w : ℝ) : volume.real (cut u v w) = volume.real (region u v w) := by
  have hm : MeasurableSet (region u v w) := by
    rw [region_image]
    exact splitE.measurableSet_image.mpr (closed ..).measurableSet
  exact split_mp.measureReal_preimage hm.nullMeasurableSet
end Planar.JW
