import PUWeight

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PU
open Dimension NP NJ KY LD LY OD
variable {K : Profile₂} {p q : Dual 2} {x : Space 2}
  {s A B : ℝ} {l₀ : JD.Test PI.Z} {F L : ℝ → ℝ}

/-- A single contact fiber, including a fiber of zero angular mass. -/
theorem lower_fiber (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s F L)
    (hc : PK.pivot s K x l₀ ∈ Ioo (-1:ℝ) 1)
    (hx : x ∈ K.body) (hp : p ∈ bodyPolar K.body) (hpx : p x=1)
    (hwall : ∀ (q : Dual 2) (A B : ℝ), 0 ≤ A → 0 ≤ B → 0 ≤ ∫ ω in normal K ⁻¹' {p},
      PK.excess s K x l₀ ω*((K.r ω)^2*PE.axis q x A B (PJ.location K ω)) ∂σ 2) :
    (∫ ω : Dir 2, if normal K ω=p then (K.r ω)^2 else 0 ∂σ 2) *
      (-L (-PK.pivot s K x l₀)) ≤
    (∫ ω : Dir 2, if normal K ω=p then (K.r ω)^2*PK.centered s K x l₀ ω else 0 ∂σ 2) := by
  obtain ⟨q,A,B,hA,hB,hu⟩ := uniform hp hx hpx
  have hm := moment hs hu (hwall q A B hA hB)
  have hw := PRate.weighted hs hq hc l₀ (weight_int K p) (weight_nn K p) hu hm
  have he : -(∫ ω : Dir 2, if normal K ω=p then (K.r ω)^2*PK.centered s K x l₀ ω
      else 0 ∂σ 2) =
       ∫ ω, weight K p ω*(-PK.α s l₀ ω+PK.pivot s K x l₀) ∂σ 2 := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with ω
    by_cases hω : normal K ω = p
    · simp only [if_pos hω,weight,PK.centered]
      ring
    simp [weight,hω]
  rw [← he] at hw
  rw [mul_neg]
  exact neg_le.mp hw

/-- The polar segment has at most two active endpoints. Applying the
fiber estimate to each endpoint transfers it to the conditional mean
on the entire zero-support set. -/
theorem lower_nonneg (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s F L)
    (hc : PK.pivot s K x l₀ ∈ Ioo (-1:ℝ) 1)
    (hv : volume.real K.body=1) (hx : x ∈ K.body)
    (hwall : ∀ (p q : Dual 2) (A B : ℝ), 0 ≤ A → 0 ≤ B → 0 ≤ ∫ ω in normal K ⁻¹' {p},
      PK.excess s K x l₀ ω*((K.r ω)^2*PE.axis q x A B (PJ.location K ω)) ∂σ 2) :
    ∀ᵐ ω ∂σ 2, normal K ω x=1 →
      -L (-PK.pivot s K x l₀) ≤ PM.average K (PK.centered s K x l₀) ω := by
  apply PQ.lower hx (PS.center_meas hs K x l₀).aemeasurable (PS.center_bound hs hv hx l₀)
  exact fun p hp hpx => lower_fiber hs hq hc hx hp hpx (hwall p)

theorem lower (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s F L)
    (hc : PK.pivot s K x l₀ ∈ Ioo (-1:ℝ) 1)
    (hv : volume.real K.body=1) (hx : x ∈ K.body)
    (hwall : ∀ (p q : Dual 2) (A B : ℝ), 0 ≤ ∫ ω in normal K ⁻¹' {p},
      PK.excess s K x l₀ ω*((K.r ω)^2*PE.axis q x A B (PJ.location K ω)) ∂σ 2) :
    ∀ᵐ ω ∂σ 2, normal K ω x=1 →
      -L (-PK.pivot s K x l₀) ≤ PM.average K (PK.centered s K x l₀) ω :=
  lower_nonneg hs hq hc hv hx (fun p q A B _ _ => hwall p q A B)

end Planar.PU
