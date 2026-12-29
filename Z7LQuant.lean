import Z7LClip
import Z7LCross
import BLLift
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z7
open JA
set_option maxHeartbeats 900000
open CX
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {U : Ω → ℝ} {V : Ω' → ℝ} {n : ℕ} {F : ℝ → ℝ} {c d x y t u v : ℝ}

attribute [local instance] uprob
local notation "I" => Ioo (0:ℝ) 1

theorem qmono (P : Measure ℝ) : MonotoneOn (quantile P) I := by
  intro u hu v hv huv
  exact (quantile_le hu _).mpr (huv.trans ((quantile_le hv _).mp le_rfl))

theorem contract (h : Match μ U ν V F n 0 c) :
    MonotoneOn (fun t => quantile (lifted ν V) t - quantile (lifted μ U) t) I := by
  let P := lifted ν V
  let Q := lifted μ U
  intro a ha b hb hab
  have qa : a ≤ cdf Q (quantile Q a) := (quantile_le ha _).mp le_rfl
  have qb : b ≤ cdf P (quantile P b) := (quantile_le hb _).mp le_rfl
  change quantile P a - quantile Q a ≤ quantile P b - quantile Q b
  by_contra! l
  -- The quantity at a would be larger, so the lower tail at b would be wider.
  have b0 : 0 ≤ quantile P b - quantile Q b :=
    sub_nonneg.mpr ((quantile_le hb _).mpr (qb.trans (base_dom h _)))
  obtain ⟨d,hd1,hd2⟩ := exists_between l
  have h1 : cdf P (quantile Q a+d) < a := lt_of_not_ge fun he =>
    hd2.not_le (by linarith [(quantile_le ha _).mpr he])
  have h2 : cdf Q (quantile P b-d) < b := lt_of_not_ge fun he =>
    hd1.not_le (by linarith [(quantile_le hb _).mpr he])
  have h3 : quantile Q a+d < quantile P b := by linarith [qmono P ha hb hab]
  have h4 := crossing h (b0.trans hd1.le) h3
    (by rw [add_sub_cancel_right]; exact h1.trans_le qa)
  exact h2.not_le (qb.trans h4)

def centeredQ (P : Measure ℝ) (m : ℝ) (u : ℝ) := quantile P u - m

theorem momentsQ (hu : Measurable U) (hi : Integrable U μ)
    (hs : Integrable (fun t => U t^2) μ) :
    let X := centeredQ (lifted μ U) ((∫ t, U t ∂μ)+1)
    Integrable X unitM ∧ Integrable (fun t => X t^2) unitM ∧
    (∫ t, X t ∂unitM) = 0 ∧
    second X = (∫ t,(U t-∫ w, U w ∂μ)^2 ∂μ)+1 := by
  letI := lp (μ:=μ) hu
  have qe := (quantile_mp (lifted μ U)).map_eq
  let m := (∫ t, U t ∂μ)+1
  have hn : Integrable (quantile (lifted μ U)) unitM := by
    have h : Integrable id (lifted μ U) :=
      (integrable_map_measure measurable_id.aestronglyMeasurable (zm hu).aemeasurable).mpr (Z_int hi)
    rw [← qe,integrable_map_measure measurable_id.aestronglyMeasurable
      (quantile_meas _).aemeasurable] at h
    exact h
  have hx : Integrable (fun t => quantile (lifted μ U) t ^ 2) unitM := by
    have h : Integrable (fun t => t^2) (lifted μ U) :=
      (integrable_map_measure (by fun_prop) (zm hu).aemeasurable).mpr (BL.lift_square hi hs).1
    rw [← qe,integrable_map_measure (by fun_prop) (quantile_meas _).aemeasurable] at h
    exact h
  have hd (g : ℝ → ℝ) (hg : Measurable g) :
      (∫ t, g (quantile (lifted μ U) t) ∂unitM) =
      ∫ t, g (Z U t) ∂μ.prod noise := by
    rw [← integral_map (quantile_meas _).aemeasurable hg.aestronglyMeasurable,qe,
      lifted,integral_map (zm hu).aemeasurable hg.aestronglyMeasurable]
  refine ⟨hn.sub (integrable_const _),(Ref.square_center hn hx m).1,?_,?_⟩
  · unfold centeredQ
    rw [integral_sub hn (integrable_const _),hd (fun t => t) measurable_id,integral_const,
      measureReal_univ_eq_one,one_smul]
    exact sub_eq_zero.mpr (Z_mean hi)
  · unfold second centeredQ
    rw [hd (fun t => (t-m)^2) (by fun_prop),show m = ∫ z,Z U z ∂μ.prod noise from (Z_mean hi).symm,
      BL.lift_variance hi hs]


theorem paired {P Q : Measure ℝ} {a b : ℝ}
    (ix : Integrable (centeredQ P a) unitM)
    (iy : Integrable (centeredQ Q b) unitM)
    (sx : Integrable (fun t => centeredQ P a t^2) unitM)
    (sy : Integrable (fun t => centeredQ Q b t^2) unitM)
    (zx : ∫ t, centeredQ P a t ∂unitM = 0)
    (zy : ∫ t, centeredQ Q b t ∂unitM = 0)
    (mc : MonotoneOn (fun t => quantile P t-quantile Q t) I) :
    Pair (centeredQ P a) (centeredQ Q b) := by
  have mm {i j} (hi : i ∈ I) (hj : j ∈ I) (h : i ≤ j) :
      quantile P i - quantile Q i ≤ quantile P j - quantile Q j := mc hi hj h
  refine ⟨ix,iy,sx,sy,zx,zy,?_,?_,?_⟩
  · intro i hi j hj hij
    simp only [centeredQ] at *
    have h : i ≤ j := le_of_not_gt fun l => by linarith only [hij,qmono P hj hi l.le]
    constructor <;> linarith only [mm hi hj h,qmono Q hi hj h]
  · intro i hi j hj hij
    simp only [centeredQ] at *
    rcases le_total i j with h|h
    · linarith only [mm hi hj h,qmono Q hi hj h,hij]
    linarith only [mm hj hi h,qmono Q hj hi h,hij]
  · intro i hi j hj hij
    simp only [centeredQ] at *
    have h : i ≤ j := le_of_not_gt fun l => by linarith only [hij,qmono Q hj hi l.le]
    linarith only [mm hi hj h]

end Planar.Z7
