import LPWalls
import LPGraph
import LPSlide

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

open Dimension KL.Plane
variable {K P J B T : Set (Space 2)} {R p k g : ℝ}

namespace Curve
variable {B' : Set E} (P : KL.Face B' up) (Q : KL.Face B' down)

theorem surface_eq (hA : KL.Body A) :
    2*KL.mixed A B' = ∫ ω, (surfaceData P Q).obs A ω ∂base := by
  have hB : KL.Body B' := ⟨P.compact,P.convex,P.nonempty⟩
  obtain ⟨W,hW⟩ := hA.selects
  obtain ⟨U,hU⟩ := first hB up
  obtain ⟨D,hD⟩ := first hB down
  have hZ : Selects B' (U,D) := ⟨hU.1,hD.1⟩
  have hs := (sample_limit (hA.add hB) (hW.add hZ)).sub (sample_limit hA hW)
  have ht := hs.sub (sample_limit hB hZ)
  have h₁ := slide_cross (graph P 0) hA hW.1 P.l rfl
    (fun p => (graph_x P hU 0 p).symm) (fun p => (graph_y P hU 0 p).symm)
  have h₂ := slide_cross (graph Q 1) hA hW.2 Q.l (by change -(0:ℝ)=0; exact neg_zero)
    (fun p => (graph_x Q hD 1 p).symm) (fun p => (graph_y Q hD 1 p).symm)
  have he : volume.real (A+B')-volume.real A-volume.real B' =
      payment (graph P 0) A up + payment (graph Q 1) A down := by
    apply tendsto_nhds_unique ht
    refine (h₁.add h₂).congr' (Eventually.of_forall ?_)
    intro n
    simp only [sample,Prod.fst_add,Prod.snd_add]
    ring
  have hw : Weight base (fun _ => 1) 1 := ⟨aestronglyMeasurable_const,
    Eventually.of_forall (fun _ => ⟨zero_le_one,le_rfl⟩)⟩
  have hi := (surfaceData P Q).integrate hA hw
  simp only [one_mul] at hi
  rw [hi,KL.mixed,he,payment,payment,tip,tip]
  simp only [surfaceData,wall_eval,show (graph P 0).c=P.F P.l by rfl,
    show (graph Q 1).c=Q.F Q.l by rfl]
  ring

end Curve

open Curve

/-- Every planar compact convex set has an explicit, balanced surface measure.
The four labels give upper graph, lower graph, left wall and right wall. -/
theorem surface_exists {e : E ≃L[ℝ] Space 2} (he : MeasurePreserving e volume volume)
    (hK : LH.Body K) :
    ∃ M : Data base, M.surface e K := by
  have h := hK.pre e
  obtain ⟨P⟩ := face_exists h.compact h.convex h.nonempty up
  obtain ⟨Q⟩ := face_exists h.compact h.convex h.nonempty down
  refine ⟨surfaceData P Q,balanced P Q,fun A hA => ?_⟩
  rw [← LH.pull hA hK he]
  exact surface_eq P Q (hA.pre e)

end Planar.LP
