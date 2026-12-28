import NJWindow
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

attribute [local instance] ballFinite

def mean (r : ℝ) (F : Space n → Space n) (x : Space n) := (mass n r)⁻¹ • window r F x

theorem mean_c (r : ℝ) (hF : LipschitzWith L F) : Continuous (mean r F) :=
  continuous_const.smul (window_c r hF)

theorem at_point (hr : 0<r) (hF : LipschitzWith L F) (x : Space n) :
    ‖mean r F x-F x‖^2 ≤ (mass n r)⁻¹ *
      ∫ u in closedBall 0 r, ‖F (x+u)-F x‖^2 := by
  let B := closedBall (0:Space n) r
  have hb := isCompact_closedBall (0:Space n) r
  have hm : (volume.restrict B).real univ = mass n r := by
    rw [Measure.real,Measure.restrict_apply_univ];rfl
  have hi : Continuous (fun u => F (x+u)) :=
    hF.continuous.comp (continuous_const.add continuous_id')
  have hj := hi.sub (continuous_const (y:=F x))
  have h := jensen (μ:=volume.restrict B) (hm.symm ▸ mass_pos n hr)
    (hj.continuousOn.integrableOn_compact hb)
    ((hj.norm.pow 2).continuousOn.integrableOn_compact hb)
  have hw : (∫ u in B, F (x+u)) = window r F x := by
    simpa only [zero_add,add_comm x] using (window_eq F 0 x r).symm
  rw [integral_sub (hi.continuousOn.integrableOn_compact hb) (integrable_const _),
    hw,integral_const,hm] at h
  have hp := mass_pos n hr
  have hz : mean r F x-F x = (mass n r)⁻¹ • (window r F x-mass n r • F x) := by
    rw [smul_sub,inv_smul_smul₀ hp.ne']; rfl
  rw [hz,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,mul_pow]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  rw [← mul_assoc,sq,mul_assoc (mass n r)⁻¹,inv_mul_cancel₀ hp.ne',mul_one]

theorem approximation (hr : 0<r) (hF : LipschitzWith L F)
    (hs : IsCompact S) (hc : IsCompact C) (hn : cthickening r S ⊆ C) :
    (∫ x in S, ‖mean r F x-F x‖^2) ≤ r^2 * ∫ x in C, energy F x := by
  let g (x u : Space n) := ‖F (x+u)-F x‖^2
  let B := closedBall (0:Space n) r
  let μ := volume.restrict S
  let ν := volume.restrict B
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
  have hi : Integrable (Function.uncurry g) (μ.prod ν) := by
    have h₀ : Continuous (Function.uncurry g) :=
      (((hF.continuous.comp (continuous_fst.add continuous_snd)).sub
        (hF.continuous.comp continuous_fst)).norm.pow 2)
    unfold μ ν
    rw [Measure.prod_restrict]
    exact h₀.continuousOn.integrableOn_compact (hs.prod (isCompact_closedBall _ _))
  refine (integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _))
    (hi.integral_prod_left.const_mul (mass n r)⁻¹)
    (Eventually.of_forall (at_point hr hF))).trans ?_
  change (∫ x, (mass n r)⁻¹ * ∫ u, g x u ∂ν ∂μ) ≤ _
  rw [integral_const_mul,integral_integral_swap hi]
  have hp := mass_pos n hr
  apply (inv_mul_le_iff₀ hp).mpr
  have hm : (∫ _ in B, r^2 * ∫ x in C, energy F x) =
      mass n r * (r^2 * ∫ x in C, energy F x) := by rw [setIntegral_const,smul_eq_mul];rfl
  rw [← hm]
  refine integral_mono_ae hi.integral_prod_right (integrable_const _) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=B) measurableSet_closedBall] with u hu
  exact shift_energy hF hs hc hn (by simpa only [dist_zero_right] using mem_closedBall.mp hu)

end Planar.NJ

