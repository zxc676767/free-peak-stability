import Plus
import Line

/-! Mellin jets and profile comparison. A radius is only constrained on
[0,1], so all auxiliary comparison functions are extended by zero outside
the open unit interval. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace Planar.Compare

def M (f : ℝ → ℝ) (q : ℝ) := ∫ t in Ioo (0:ℝ) 1, t^(q-1)*f t

def mix (D E : ℝ → ℝ) :=
  (Ioo (0:ℝ) 1).indicator (fun t => (D t + E t)/2)

def gapZ (D E : ℝ → ℝ) :=
  (Ioo (0:ℝ) 1).indicator (fun t => (1-D t)/t - (1-E t)/t)

def diff (D E : ℝ → ℝ) (t : ℝ) := mix D E t * gapZ D E t

theorem mix_eq (D E : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    mix D E t = (D t + E t)/2 := indicator_of_mem ht _

theorem gapZ_eq (D E : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    gapZ D E t = (1-D t)/t - (1-E t)/t := indicator_of_mem ht _

variable {D E f : ℝ → ℝ} {q v : ℝ}

private lemma repr_nice (h : Radius D) :
    ∃ z : ℝ → ℝ, Measurable z ∧ (∀ t, z t ∈ Icc (0:ℝ) 1) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, D t = 1-t*z t := by
  obtain ⟨μ, hμ, _, he⟩ := h.law
  exact ⟨cdfL μ, cdfL_measurable μ, cdfL_mem μ, he⟩

theorem nice_mix (hd : Radius D) (he : Radius E) : Nice (mix D E) := by
  obtain ⟨z, hm, hz, hd'⟩ := repr_nice hd
  obtain ⟨w, hn, hw, he'⟩ := repr_nice he
  have h : mix D E = (Ioo (0:ℝ) 1).indicator (fun t => (1-t*z t+(1-t*w t))/2) := by
    apply indicator_congr
    intro t ht
    dsimp
    rw [hd' t ht, he' t ht]
  rw [h]
  apply nice_mem ((by fun_prop : Measurable
    (fun t : ℝ => (1-t*z t+(1-t*w t))/2)).indicator measurableSet_Ioo)
  intro t ht
  rw [indicator_of_mem ht]
  have h₁ := mul_nonneg ht.1.le (hz t).1
  have h₂ := mul_nonneg ht.1.le (hw t).1
  have h₃ := mul_le_of_le_one_right ht.1.le (hz t).2
  have h₄ := mul_le_of_le_one_right ht.1.le (hw t).2
  exact ⟨by linarith [ht.2], by linarith⟩

theorem nice_gapZ (hd : Radius D) (he : Radius E) : Nice (gapZ D E) := by
  obtain ⟨z, hm, hz, hd'⟩ := repr_nice hd
  obtain ⟨w, hn, hw, he'⟩ := repr_nice he
  have h : gapZ D E = (Ioo (0:ℝ) 1).indicator (fun t => z t-w t) := by
    apply indicator_congr
    intro t ht
    dsimp
    rw [hd' t ht, he' t ht, sub_sub_cancel, sub_sub_cancel,
      mul_div_cancel_left₀ _ ht.1.ne', mul_div_cancel_left₀ _ ht.1.ne']
  rw [h]
  refine ⟨(hm.sub hn).indicator measurableSet_Ioo, 1, fun t ht => ?_⟩
  rw [indicator_of_mem ht, abs_le]
  exact ⟨by linarith [(hz t).1, (hw t).2], by linarith [(hz t).2, (hw t).1]⟩

theorem nice_diff (hd : Radius D) (he : Radius E) : Nice (diff D E) :=
  (nice_mix hd he).mul (nice_gapZ hd he)

private lemma log_bound {t r : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hr : 0 < r) :
    ‖t^r * Real.log t‖ ≤ 1/r := by
  have hp := Real.rpow_pos_of_pos ht.1 r
  have hl := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hp.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hp.ne', Real.log_rpow ht.1] at hl
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    hp.le (Real.log_nonpos ht.1.le ht.2.le)), le_div_iff₀ hr]
  linarith only [hl,hp]

theorem mellin_integrable (hf : Nice f) (n : ℕ) (hq : 0 < q) :
    Integrable (fun t : ℝ => t^(q-1) * (f t * (Real.log t)^n)) unitM := by
  induction n generalizing q with
  | zero =>
    simpa only [one_mul, pow_zero, mul_one] using
      hf.intPow (show -1 < q-1 by linarith) 1
  | succ n ih =>
    have hm := hf.meas
    refine ((ih (half_pos hq)).norm.const_mul (1/(q/2))).mono'
      (by fun_prop : Measurable
        (fun t : ℝ => t^(q-1) * (f t * (Real.log t)^(n+1)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have h : t^(q-1) * (f t * (Real.log t)^(n+1)) =
        (t^(q/2)*Real.log t) * (t^(q/2-1) * (f t * (Real.log t)^n)) := by
      have e : t^(q/2) * t^(q/2-1) = t^(q-1) := by
        rw [← Real.rpow_add ht.1, show q/2+(q/2-1) = q-1 by ring]
      rw [← e, pow_succ]
      ring
    rw [h, norm_mul]
    exact mul_le_mul_of_nonneg_right (log_bound ht (half_pos hq)) (norm_nonneg _)

theorem mellin_deriv (hf : Nice f) (n : ℕ) (hq : 0 < q) :
    HasDerivAt (M (fun t => f t * (Real.log t)^n))
      (M (fun t => f t * (Real.log t)^(n+1)) q) q := by
  let K (k : ℕ) (x t : ℝ) := t^(x-1) * (f t * (Real.log t)^k)
  have hm (k : ℕ) (x : ℝ) : Measurable (K k x) := by
    have := hf.meas
    unfold K
    fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := K n) (F' := K (n+1)) (bound := fun t => ‖K (n+1) (q/2) t‖)
    (half_pos hq) (Eventually.of_forall fun x => (hm n x).aestronglyMeasurable)
    (mellin_integrable hf n hq) (hm (n+1) q).aestronglyMeasurable
    ?_ (mellin_integrable hf (n+1) (half_pos hq)).norm ?_).2
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    intro x hx
    rw [Real.ball_eq_Ioo] at hx
    unfold K
    rw [norm_mul, norm_mul (t^(q/2-1)), Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith [hx.1])) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    intro x _
    have hd := (Real.hasStrictDerivAt_const_rpow ht.1 (x-1)).hasDerivAt.comp x
      ((hasDerivAt_id' x).sub_const 1)
    unfold K
    convert hd.mul_const (f t * (Real.log t)^n) using 1
    ring

theorem mellin_jet (hf : Nice f) (hq : 0 < q) :
    DifferentiableAt ℝ (M f) q ∧ DifferentiableAt ℝ (deriv (M f)) q ∧
    deriv (M f) q = M (fun t => f t * Real.log t) q ∧
    deriv (deriv (M f)) q = M (fun t => f t * (Real.log t)^2) q := by
  have h (x : ℝ) (hx : 0 < x) :
      HasDerivAt (M f) (M (fun t => f t * Real.log t) x) x := by
    simpa only [pow_zero, mul_one, zero_add, pow_one] using mellin_deriv hf 0 hx
  have he : deriv (M f) =ᶠ[𝓝 q] M (fun t => f t * Real.log t) :=
    (eventually_gt_nhds hq).mono fun x hx => (h x hx).deriv
  have h₂ := mellin_deriv hf 1 hq
  simp only [pow_one] at h₂
  have hd := h₂.congr_of_eventuallyEq he
  exact ⟨(h q hq).differentiableAt, hd.differentiableAt, (h q hq).deriv, hd.deriv⟩

private lemma mellin_identity {z w : ℝ → ℝ} (hz : Nice z) (hw : Nice w)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, D t = 1-t*z t)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, E t = 1-t*w t) (hq : 0 < q) :
    2*q*(q+1)*M (diff D E) q =
      2*(q+1)*(rho q z-rho q w) - q*(piM q (fun t => z t ^ 2) - piM q (fun t => w t ^ 2)) := by
  have hf : Integrable (fun t => 2*(q+1)*(q*t^(q-1)*z t - q*t^(q-1)*w t)) unitM :=
    ((hz.ir hq).sub (hw.ir hq)).const_mul _
  have hg : Integrable (fun t => q*((q+1)*t^q*z t^2 - (q+1)*t^q*w t^2)) unitM :=
    ((hz.sq.ip hq).sub (hw.sq.ip hq)).const_mul _
  unfold M rho piM
  rw [← integral_sub (hz.ir hq) (hw.ir hq), ← integral_sub (hz.sq.ip hq) (hw.sq.ip hq),
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hf hg]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only [diff]
  rw [mix_eq D E ht, gapZ_eq D E ht, hd t ht, he t ht, sub_sub_cancel, sub_sub_cancel,
    mul_div_cancel_left₀ _ ht.1.ne', mul_div_cancel_left₀ _ ht.1.ne',
    Real.rpow_sub_one ht.1.ne']
  have ht0 := ht.1
  field_simp
  ring

theorem W_diff (hd : Radius D) (he : Radius E) (hq : 0 < q) (hm : mStar D q = mStar E q) :
    radiusW E q - radiusW D q = 2*(q+1)*M (diff D E) q := by
  obtain ⟨μ,hμ,hs,hD⟩ := hd.law
  obtain ⟨ν,hν,ht,hE⟩ := he.law
  have hz := nice_mem (cdfL_measurable μ) (fun t _ => cdfL_mem μ t)
  have hw := nice_mem (cdfL_measurable ν) (fun t _ => cdfL_mem ν t)
  have h := mellin_identity hz hw hD hE hq
  rw [mStar_via_rho hz hD hq, mStar_via_rho hw hE hq, sub_right_inj] at hm
  rw [(radius_moments hs hD hq).2, (radius_moments ht hE hq).2,
    ← layer_W hs hq, ← layer_W ht hq, hm]
  rw [hm] at h
  apply mul_left_cancel₀ hq.ne'
  linarith only [h]

private lemma P_aux {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    transform μ q = q*(q+1)/2 + (1-q^2)*rho q (cdfL μ) -
      q*(1-q)/2*piM q (fun t => cdfL μ t ^ 2) := by
  have h := layer_W hs hq
  rw [layer_R hs hq, momW] at h
  rw [layer_R hs hq, transform]
  linear_combination (q*(1-q)/2)*h

variable {ν ν' : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem mellin_diff (h : Profile D ν) (h' : Profile E ν') (hv : 0 < v) :
    P ν v - P ν' v = Delta.c v * M (diff D E) v := by
  obtain ⟨μ,hμ,hs,hD,_,hP⟩ := h.representation
  obtain ⟨μ',hμ',ht,hE,_,hQ⟩ := h'.representation
  have hz := nice_mem (cdfL_measurable μ) (fun t _ => cdfL_mem μ t)
  have hw := nice_mem (cdfL_measurable μ') (fun t _ => cdfL_mem μ' t)
  have key := mellin_identity hz hw hD hE hv
  rw [hP v hv, hQ v hv, P_aux hs hv, P_aux ht hv, Delta.c]
  linear_combination ((v-1)/2)*key

end Planar.Compare
