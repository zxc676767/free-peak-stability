import PHResult
import OKBand
import KGProfile
import KGMix

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}

/-- Euclidean coordinates adapted to the segment, with no distortion of area. -/
theorem frame (v : Space 2) :
    ∃ e : KG.E ≃L[ℝ] Space 2, MeasurePreserving e volume volume ∧
      (∀ z, ‖e z‖^2 = z.1^2+z.2^2) ∧ e (0,‖v‖) = v := by
  let f : KG.E ≃L[ℝ] Space 2 := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  have hf : MeasurePreserving f volume volume :=
    (PiLp.volume_preserving_equiv_symm (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hn (z : KG.E) : ‖f z‖^2 = z.1^2+z.2^2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs]
    rfl
  have ht : ‖f (0,‖v‖)‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),hn]
    simp
  let F := Submodule.reflection (ℝ ∙ (f (0,‖v‖) - v))ᗮ
  exact ⟨f.trans F.toContinuousLinearEquiv,F.measurePreserving.comp hf,
    fun z => (congrArg (fun x : ℝ => x^2) (F.norm_map (f z))).trans (hn z),
    Submodule.reflection_sub ht⟩

def vertical (d : ℝ) : Set KG.E := {0} ×ˢ Icc 0 d

theorem vertical_mem {z : KG.E} : z ∈ vertical d ↔ z.1=0 ∧ z.2 ∈ Icc 0 d := Iff.rfl

theorem vertical_vol (d : ℝ) : volume.real (vertical d) = 0 := by
  change ((volume : Measure ℝ).prod volume ({0} ×ˢ Icc (0:ℝ) d)).toReal = 0
  simp [Measure.prod_prod]

theorem vertical_pre (hd : 0<d) (he : e (0,d) = b-a) :
    e ⁻¹' move a (segment ℝ a b) = vertical d := by
  have eq (t : ℝ) : (1-t) • a + t • b - a = e (0,t*d) := by
    rw [show ((0,t*d) : KG.E) = t • (0,d) by simp, map_smul,he,smul_sub,sub_smul,one_smul]
    abel
  ext z
  rw [vertical_mem,mem_preimage,move,segment_eq_image]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,hz⟩
    dsimp only at hz
    rw [eq] at hz
    rw [← e.injective hz]
    exact ⟨rfl,mul_nonneg ht.1 hd.le,mul_le_of_le_one_left hd.le ht.2⟩
  rintro ⟨hz,hz'⟩
  refine ⟨_,⟨z.2/d,⟨div_nonneg hz'.1 hd.le,(div_le_one hd).mpr hz'.2⟩,rfl⟩,?_⟩
  dsimp only
  rw [eq,div_mul_cancel₀ _ hd.ne',← hz]
end Planar.PX
