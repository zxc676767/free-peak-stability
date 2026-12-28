import LPFinite
import LPExists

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

variable {β : Ω → ℝ}

theorem weighted (hm : AEStronglyMeasurable β μ)
    (hb : ∀ᵐ ω ∂μ, β ω∈Icc (-g) p) :
    Weight μ (fun ω => p-β ω) (p+g) := by
  refine ⟨aestronglyMeasurable_const.sub hm,?_⟩
  filter_upwards [hb] with ω hw
  exact ⟨sub_nonneg.mpr hw.2,by linarith only [hw.1]⟩

theorem twist {f : Ω → ℝ} (h : Weight μ (fun ω => p-β ω) R) (hi : Integrable f μ) :
    (∫ ω, β ω*f ω ∂μ) = p*(∫ ω, f ω ∂μ) - ∫ ω, (p-β ω)*f ω ∂μ := by
  rw [← integral_const_mul,← integral_sub (hi.const_mul p) (h.int hi)]
  apply integral_congr_ae
  filter_upwards with ω
  ring

theorem twist_balance (h : Weight μ (fun ω => p-β ω) R) (hb : M.balanced β)
    (h₀ : M.balanced (fun _ => 1)) : M.balanced (fun ω => p-β ω) := by
  simp only [balanced,one_mul] at h₀
  rw [balanced,twist h M.U.mass,twist h M.D.mass,twist h M.il,twist h M.ir,
    twist h M.U.moment,twist h M.D.moment] at hb
  constructor
  · rw [h₀.1] at hb
    linarith only [hb.1]
  linarith only [hb.2,congrArg (fun a => p*a) h₀.2]

theorem zero_mean (hK : LH.Body K) (hv : volume.real K=1) (hs : M.surface e K)
    (h : Weight μ (fun ω => p-β ω) R)
    (hz : (∫ ω, β ω * M.obs (e ⁻¹' K) ω ∂μ) = 0) :
    (∫ ω, (p-β ω) * M.obs (e ⁻¹' K) ω ∂μ) = 2*p := by
  rw [twist h (M.int (hK.pre e)),← hs.2 _ hK,LH.diagonal hK,hv] at hz
  linarith only [hz]

theorem pairing (hB : LH.Body B) (hs : M.surface e K)
    (h : Weight μ (fun ω => p-β ω) R) (hp : M.test e (fun ω => p-β ω) P) :
    (∫ ω, β ω * M.obs (e ⁻¹' B) ω ∂μ)/2 =
      p*Plane.mixed B K - Plane.mixed B P := by
  rw [twist h (M.int (hB.pre e)),← hs.2 _ hB,← hp _ hB]
  ring
end Data

end Planar.LP
