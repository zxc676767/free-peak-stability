import OPMass
import Mathlib.Analysis.Normed.Group.BallSphere

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZT
open Ref
open Dimension NP NJ OP
variable {n : ℕ} {K : Set (Space n)} {F : Dir n → ℝ}

/-- Antipodal invariance for the spherical measure used by the radial formula. -/
theorem antipodal (n : ℕ) : MeasurePreserving Neg.neg (σ n) (σ n) := by
  refine ⟨measurable_neg,?_⟩
  ext A hA
  have hi : (Subtype.val '' (-A) : Set (Space n)) = -(Subtype.val '' A) := by
    rw [←image_neg_eq_neg,←image_neg_eq_neg,image_image,image_image]
    rfl
  rw [Measure.map_apply measurable_neg hA,σ,Measure.toSphere_apply' _ (measurable_neg hA),
    Measure.toSphere_apply' _ hA,Set.neg_preimage,hi,Set.smul_neg,Measure.measure_neg]

theorem power_even (hK : ∀ y∈K, -y∈K) (ω : Dir n) : power K (-ω)=power K ω := by
  change (gauge K (-ω.1))⁻¹ ^ n = (gauge K ω.1)⁻¹ ^ n
  rw [gauge_neg hK]

/-- The volume-weighted mean of an odd trace on a symmetric body vanishes. -/
theorem odd_mean (hK : ∀ y∈K, -y∈K) (hF : ∀ᵐ ω ∂σ n, F (-ω) = -F ω) :
    (∫ ω, power K ω * F ω ∂σ n)=0 := by
  have h : (∫ ω, power K ω * F ω ∂σ n) = -(∫ ω, power K ω * F ω ∂σ n) := by
    rw [←integral_neg]
    refine ((antipodal n).integral_comp measurableEmbedding_neg
      (fun ω => power K ω * F ω)).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [hF] with ω hω
    simp only [power_even hK,hω,mul_neg]
  linarith only [h]

theorem nu_odd (hk : PR.Solid K) (hz : 0∈interior K) (hK : ∀ y∈K, -y∈K) :
    ∀ᵐ ω ∂σ n, nu K 0 (-ω) = -nu K 0 ω := by
  let J := prof hk hz
  have he : J.body = K := OP.center_id K
  have he' (ω : Dir n) : J.r (-ω)=J.r ω := by
    change (gauge (center K 0) (-ω.1))⁻¹ = (gauge (center K 0) ω.1)⁻¹
    rw [OP.center_id,gauge_neg hK]
  filter_upwards [LD.normal_ae J,(antipodal n).quasiMeasurePreserving.ae
    (LD.normal_ae J)] with ω hω hω'
  rw [nu,nu,dif_pos (And.intro hk hz),dif_pos (And.intro hk hz)]
  apply Eq.symm
  apply hω'.2
  constructor
  · intro y hy
    have hp := hω.1.1 (-y) (by rw [he] at hy ⊢; exact hK y hy)
    simpa only [map_neg,ContinuousLinearMap.neg_apply] using hp
  rw [he',ContinuousLinearMap.neg_apply,show (-ω).1= -ω.1 from rfl,map_neg,neg_neg]
  exact hω.1.2

end Planar.ZT
