import Z7PBase
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7P
open QP
variable {m k : ℕ} {c γ d a u v x y : ℝ}

def init (c : ℝ) := (Ico (0:ℝ) 1).indicator
  (fun x => Real.exp (reserve c * Real.log (1-x))/(1-c))

theorem init_meas (c : ℝ) : Measurable (init c) :=
  Measurable.indicator (by fun_prop) measurableSet_Ico

theorem init_pos (hc : c < 1) (x : ℝ) : 0 < init c x ↔ x ∈ Ico (0:ℝ) 1 := by
  unfold init
  by_cases hx : x ∈ Ico (0:ℝ) 1
  · rw [indicator_of_mem hx]
    exact iff_of_true (div_pos (Real.exp_pos _) (sub_pos.mpr hc)) hx
  rw [indicator_of_not_mem hx]
  exact iff_of_false (lt_irrefl _) hx

theorem init_nn (hc : c < 1) (x : ℝ) : 0 ≤ init c x :=
  indicator_nonneg (fun _ _ => (div_pos (Real.exp_pos _) (sub_pos.mpr hc)).le) _

theorem init_log (hc : c < 1) (hx : x ∈ Ico (0:ℝ) 1) :
    Real.log (init c x) = reserve c * Real.log (1-x) - Real.log (1-c) := by
  rw [init,indicator_of_mem hx,Real.log_div (Real.exp_pos _).ne' (sub_pos.mpr hc).ne',Real.log_exp]

theorem init_pull (hc : c < 1) {e : ℝ} (he : 0 ≤ e) :
    init c (first c e) = Real.exp (-c*e)/(1-c) := by
  rw [init,indicator_of_mem (first_mem hc he)]
  simp only [first,sub_sub_cancel,Real.log_exp,reserve]
  have h := (sub_pos.mpr hc).ne'
  congr 2
  field_simp
  ring

theorem first_push (hc : c < 1) :
    CX.noise.map (first c) = volume.withDensity (fun x => ENNReal.ofReal (init c x)) := by
  let deriv := fun e => (1-c)* Real.exp (-(1-c)*e)
  have hd (e : ℝ) : HasDerivAt (first c) (deriv e) e := by
    have hh := (((hasDerivAt_id' e).const_mul (-(1-c))).exp).const_sub 1
    convert hh using 1
    unfold deriv
    ring
  have hi : InjOn (first c) (Ici 0) := by
    intro x _ y _ h
    simp only [first,sub_right_inj] at h
    exact mul_left_cancel₀ (neg_ne_zero.mpr (sub_pos.mpr hc).ne') (Real.exp_injective h)
  have im : first c '' (Ici 0) = Ico 0 1 := by
    ext y
    constructor
    · rintro ⟨e,h,rfl⟩
      exact first_mem hc h
    intro hy
    have hy1 := sub_pos.mpr hy.2
    refine ⟨-Real.log (1-y)/(1-c),div_nonneg
      (neg_nonneg.mpr (Real.log_nonpos hy1.le (sub_le_self _ hy.1))) (sub_pos.mpr hc).le,?_⟩
    rw [first,show -(1-c)*(-Real.log (1-y)/(1-c)) = Real.log (1-y) by
      have := (sub_pos.mpr hc).ne';field_simp;ring,
      Real.exp_log hy1,sub_sub_cancel]
  apply Measure.ext_of_lintegral
  intro f hf
  let g := fun x => ENNReal.ofReal (init c x) * f x
  have hg : (∫⁻ x, g x) = ∫⁻ x in Ico 0 1, g x := by
    rw [←lintegral_indicator measurableSet_Ico]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Ico (0:ℝ) 1
    · rw [indicator_of_mem hx]
    simp [g,init,hx]
  rw [lintegral_map hf (first_meas _),QL.lin_noise,
    lintegral_withDensity_eq_lintegral_mul _ (init_meas c).ennreal_ofReal hf]
  refine Eq.trans ?_ hg.symm
  rw [←im, QL.jac measurableSet_Ici (fun x _ => hd x) hi]
  refine setLIntegral_congr_fun measurableSet_Ici (Eventually.of_forall fun x hx => ?_)
  dsimp only [g,deriv]
  have hp := sub_pos.mpr hc
  rw [init_pull hc hx,← mul_assoc,abs_of_pos (by positivity : 0 < (1-c)*Real.exp (-(1-c)*x)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  rw [mul_assoc,← Real.exp_add,mul_comm]
  congr 2
  ring

end Planar.Z7P
