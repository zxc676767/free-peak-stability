import QBMoveScalar
import LDTrialL1

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.QB
open LD
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
  {K : Profile μ} {G V : ℕ → Profile μ}
  {a d : ℕ → ℝ} {b : ℕ → E} {β : ℝ} {x : E}

/-- Strong first variation of every positive integral power of the radius,
    for simultaneous translations and changes of scale of varying profiles. -/
theorem profile_limit (hn : 0<n) (hG : closeTo K G) (hV : closeTo K V)
    (hd : ∀ j, 0<d j) (ha : Tendsto a atTop (𝓝 β)) (hb : Tendsto b atTop (𝓝 x))
    (hh : ∀ᶠ j in atTop, 0 ≤ 1+d j*a j ∧ Trial (G j) (V j) (d j) (a j) (b j)) :
    Tendsto (fun j => ∫ ω, |((V j).r ω^n-(G j).r ω^n)/d j -
      (n:ℝ)*K.r ω^n*(β+normal K ω x)| ∂μ.toSphere) atTop (𝓝 0) := by
  let A := max ‖x‖ |β| + 1
  have hx : ‖x‖ < A := (le_max_left _ _).trans_lt (lt_add_one _)
  have ht : |β| < A := (le_max_right _ _).trans_lt (lt_add_one _)
  have hB : ∀ᶠ j in atTop, ‖b j‖ ≤ A ∧ |a j| ≤ A := by
    filter_upwards [hb.norm.eventually_lt_const hx,ha.abs.eventually_lt_const ht] with j h h'
    exact ⟨h.le,h'.le⟩
  have hβ : IsBoundedUnder (· ≤ ·) atTop (norm ∘ b) := ⟨A,hB.mono fun _ h => h.1⟩
  have hα : IsBoundedUnder (· ≤ ·) atTop (norm ∘ a) := by
    refine ⟨A,show ∀ᶠ j in atTop, ‖a j‖ ≤ A from ?_⟩
    simpa [Real.norm_eq_abs] using hB.mono (fun _ h => h.2)
  obtain ⟨C,hC⟩ := trial_envelope hG hV hd hB hh
  obtain ⟨M,hM,h⟩ := profile_bound K
  obtain ⟨_,hk⟩ := (h (fun _ => K) (by simp [closeTo])).exists
  let D := M*A+A
  let L := (n:ℝ)*M^(n-1)*(C+M*D) + (n:ℝ)*M^n*D
  rw [← integral_zero (sphere (0:E) 1) ℝ (μ:=μ.toSphere)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => L)
    (Eventually.of_forall fun j => ?_) ?_ (integrable_const L) ?_
  · have hm : AEMeasurable (fun ω => ((V j).r ω^n-(G j).r ω^n)/d j -
        (n:ℝ)*K.r ω^n*(β+normal K ω x)) μ.toSphere :=
      ((((rad_meas (V j)).pow_const n).sub ((rad_meas (G j)).pow_const n)).div_const _).sub
        ((aemeasurable_const.mul ((rad_meas K).pow_const n)).mul
          (aemeasurable_const.add (normal_meas K x)))
    exact (continuous_abs.measurable.comp_aemeasurable hm).aestronglyMeasurable
  · filter_upwards [hC,hB,h G hG,h V hV] with j hj hb' hg hv
    filter_upwards [hj,hg,hv,hk,(G j).ray,(V j).ray,K.ray,normal_ae K]
      with ω he hg' hv' hk' hr hu h₀ hω
    have aux (y : E) (c : ℝ) (hy : ‖y‖≤A) (hc : |c|≤A) : |normal K ω y + c| ≤ D :=
      (abs_add_le _ _).trans (add_le_add (((normal K ω).le_opNorm y).trans
        (mul_le_mul (hk'.2 _ hω.1) hy (norm_nonneg _) hM.le)) hc)
    have he' : |((V j).r ω-(G j).r ω)/d j| ≤ C+M*D := by
      have hp : |K.r ω*(normal K ω (b j)+a j)| ≤ M*D := by
        rw [abs_mul,abs_of_pos h₀.1]
        exact mul_le_mul hk'.1 (aux _ _ hb'.1 hb'.2) (abs_nonneg _) hM.le
      unfold trialError at he
      exact (sub_le_iff_le_add.mp ((le_abs_self _).trans
        ((abs_abs_sub_abs_le_abs_sub _ _).trans he))).trans (add_le_add le_rfl hp)
    rw [Real.norm_eq_abs,abs_abs]
    refine (abs_sub _ _).trans (add_le_add
      (power_bound hn hu.1 hr.1 hv'.1 hg'.1 he') ?_)
    rw [abs_mul,abs_of_pos (by exact mul_pos (by positivity : 0<(n:ℝ)) (pow_pos h₀.1 n)),
      add_comm β]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h₀.1.le hk'.1 _) (by positivity)) (aux _ _ hx.le ht.le)
      (abs_nonneg _) (by positivity)
  filter_upwards [normal_ae K,close_radial hG,close_radial hV,
    ae_all_iff.mpr (fun j => (G j).ray),ae_all_iff.mpr (fun j => (V j).ray)]
      with ω hω hr hu hg hv
  have hp := trial_pointwise hG hV hr hu hd hβ hα hh hω.2 hg hv
  have hq := ((((normal K ω).continuous.tendsto x).comp hb).add ha).const_mul (K.r ω)
  have hl : Tendsto (fun j => ((V j).r ω-(G j).r ω)/d j) atTop
      (𝓝 (K.r ω*(β+normal K ω x))) := by
    rw [add_comm β]
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hp.add hq
  simpa only [sub_self,abs_zero] using
    ((power_tendsto hn hu hr hl).sub_const ((n:ℝ)*K.r ω^n*(β+normal K ω x))).abs

end Planar.QB
