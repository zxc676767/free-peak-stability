import PGIntegrable
import LPTwist
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PG
open Dimension NP KG KL.Plane OA OC LP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b w : Ω → ℝ} {e : E ≃L[ℝ] Space 2} {R : ℝ} {U : Dual 2 → ℝ}
open LD NJ LY OD
variable {G : Profile₂} {X A : Set (Space 2)} {z x : Space 2}
  {M : LP.Data (σ 2)} {b₀ : Dir 2 → ℝ}
open JS LU JGTV ND Ref LK NA
variable {s u v : ℝ} {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b' : ℕ → Space 2}
  {hk : PR.Solid X} {hz : z∈interior X}
variable {β : Dir 2 → ℝ} {p g k d c a₀ : ℝ} {B L : ℝ → ℝ}

structure Pressure (G : Profile₂) (K : Set (Space 2)) (β : Dir 2 → ℝ) (p g k : ℝ) : Prop where
  meas : AEStronglyMeasurable β (σ 2)
  range : ∀ᵐ ω ∂σ 2, β ω∈Icc (-g) p
  trans : ∀ y, (∫ ω, β ω*density G (fun q => q y) ω ∂σ 2)=0
  mass : (∫ ω, β ω*density G (supVal K) ω ∂σ 2)=0
  contact : ∀ᵐ ω ∂σ 2, 0<density G (supVal K) ω → -k≤β ω

theorem Pressure.weight {K : Set (Space 2)} (h : Pressure G K β p g k) :
    LP.Weight (σ 2) (fun ω => p-β ω) (p+g) := LP.Data.weighted h.meas h.range

theorem Pressure.balance {K : Set (Space 2)} (h : Pressure G K β p g k) (hc : Chart G e M) :
    M.balanced (fun ω => p-β ω) := by
  apply hc.balanced h.weight
  intro y
  have ht := LP.Data.twist h.weight (coordinate G y)
  rw [h.trans] at ht
  have hz : (∫ ω, density G (fun q => q y) ω ∂σ 2)=0 := PF.variation_linear G y
  rw [hz,mul_zero,zero_sub] at ht
  exact neg_eq_zero.mp ht.symm

theorem Pressure.data (h : Pressure (prof hk hz) (center X x) β p g k)
    (hc : Chart (prof hk hz) e M) (hv : volume.real X=1) :
    (∫ ω, (p-β ω)*M.obs (e ⁻¹' center X x) ω ∂σ 2)=2*p ∧
    (∀ᵐ ω ∂σ 2, 0<M.obs (e ⁻¹' center X x) ω → p-β ω≤p+k) := by
  have hK : LH.Body (center X x) := by rw [translated]; exact move_body (LH.body hk) x
  have hV : volume.real (center X x)=1 := by rw [translated,move_vol,hv]
  constructor
  · apply M.zero_mean hK hV (hc.surface x) h.weight
    rw [← h.mass]
    exact integral_congr_ae (EventuallyEq.rfl.mul (hc.support hK))
  filter_upwards [h.contact,hc.support hK] with ω hw he
  rw [he]
  intro ha
  linarith only [hw ha]

theorem Pressure.pair (hp : Pressure (prof hk hz) (center X x) β p g k)
    (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b' X U) (hc : Chart (prof hk hz) e M) :
    (∫ ω, β ω*density (prof hk hz) U ω ∂σ 2) =
      -(∫ ω, act M e (fun ω => p-β ω) U ω ∂σ 2) := by
  have hu := hom_of_limit hl
  rw [LP.Data.twist hp.weight (integrable _ hl.2.2.2.2.2.2.2.2.1 hu)]
  have he : (∫ ω, density (prof hk hz) U ω ∂σ 2)=0 := mean_zero hs h hl hk hz
  rw [he,mul_zero,zero_sub]
  exact congrArg Neg.neg (integral_congr_ae (EventuallyEq.rfl.mul (hc U hu).symm))
end Planar.PG
