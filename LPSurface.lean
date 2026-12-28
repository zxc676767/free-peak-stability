import LPCenter
import LPSupportSet

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

open Dimension KL.Plane
variable {K P J B T : Set (Space 2)} {R p k g : ℝ}
namespace Data
variable (M : Data μ) {w : Ω → ℝ} {e : E ≃L[ℝ] Space 2}

/-- Surface measure in a choice of volume coordinates. -/
def surface (e : E ≃L[ℝ] Space 2) (K : Set (Space 2)) : Prop :=
  M.balanced (fun _ => 1) ∧ ∀ A, LH.Body A →
    2*Plane.mixed A K = ∫ ω, M.obs (e ⁻¹' A) ω ∂μ

def test (e : E ≃L[ℝ] Space 2) (w : Ω → ℝ) (P : Set (Space 2)) : Prop :=
  ∀ A, LH.Body A →
    2*Plane.mixed A P = ∫ ω, w ω * M.obs (e ⁻¹' A) ω ∂μ

theorem realize_test (he : MeasurePreserving e volume volume)
    (h : Weight μ w R) (hb : M.balanced w) :
    ∃ P, LH.Body P ∧ M.test e w P := by
  obtain ⟨Q,hQ,hq⟩ := M.realize h hb
  have hp : LH.Body (e '' Q) := ⟨hQ.compact.image e.continuous,
    hQ.convex.linear_image e.toLinearEquiv.toLinearMap,hQ.nonempty.image _⟩
  refine ⟨_,hp,fun A hA => ?_⟩
  rw [← LH.pull hA hp he,Set.preimage_image_eq _ e.injective]
  exact hq _ (hA.pre e)

theorem realize_split (hK : LH.Body K) (hv : volume.real K = 1)
    (hz : (0:Space 2)∈K) (he : MeasurePreserving e volume volume)
    (hs : M.surface e K) (hr : 0 < R) (h : Weight μ w R) (hb : M.balanced w) :
    ∃ P J, LH.Body P ∧ LH.Body J ∧ 0∈P ∧ 0∈J ∧ P+J = R • K ∧ M.test e w P := by
  obtain ⟨P,hP,hp⟩ := M.realize_test he h hb
  obtain ⟨J,hJ,hj⟩ := M.realize_test he h.rest (M.rest h hb hs.1)
  have hu (A) (hA : LH.Body A) : Plane.mixed A (P+J) = R*Plane.mixed A K := by
    rw [LH.symm,LH.add hP hJ hA,LH.symm P A,LH.symm J A]
    have hi := hj _ hA
    rw [h.split (M.int (hA.pre e)),← hs.2 _ hA,← hp _ hA] at hi
    linarith only [hi]
  obtain ⟨z,hz'⟩ := translate_of_mixed hK (hP.add hJ) hv hr hu
  have h₀ : (0:Space 2) ∈ R • K := ⟨0,hz,smul_zero _⟩
  obtain ⟨u,hu,v,hv',hsum⟩ := recenter h₀ hz'
  refine ⟨_,_,move_body hP u,move_body hJ v,move_mem hu,move_mem hv',hsum,fun A hA => ?_⟩
  rw [move_mixed,hp A hA]
end Data

end Planar.LP
