import LSChart
import LSScalar
import LTAffine
noncomputable section
open MeasureTheory Set Filter Metric Module
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LS
open Dimension
variable {n : ℕ} {A B C : Set (Space n)} {x y z : Space n} {r : ℝ}

theorem origin (h : PR.Solid C) :
    ∃ p : Space n, (0:Space n)∈ interior ((fun x => x-p) '' C) := by
  obtain ⟨p,hp⟩ := h.interior_nonempty
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  refine ⟨p,mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r,hr,?_⟩)⟩
  intro x hx
  refine ⟨x+p,he ?_,add_sub_cancel_right _ _⟩
  simpa [mem_ball, dist_eq_norm_sub] using hx

theorem scale_volume (e f : Map n) (p : Space n) {d : ℝ} (hd : 0<d)
    (h : ∀ x, f x=d • e x) (hm : MeasurePreserving f volume volume) :
    d^n*volume.real (e '' ((fun x => x-p) '' C)) = volume.real C := by
  have he : d • (e '' ((fun x => x-p) '' C)) = LT.aff f (-(f p)) '' C := by
    change (fun y => d • y) '' (e '' ((fun x => x-p) '' C)) = _
    rw [image_image,image_image]
    apply congrArg (fun g : Space n → Space n => g '' C)
    funext x
    change d • e (x-p) = -f p + f x
    rw [← h,map_sub,sub_eq_neg_add]
  have h₀ := LT.volume_aff hm (-(f p)) C
  rw [← he,Measure.real,Measure.addHaar_smul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)] at h₀
  simpa [Space,abs_of_pos hd,Measure.real] using h₀

end Planar.LS
