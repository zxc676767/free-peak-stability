import RadiusAux
import PlaneSegment
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JX
variable {n : ℕ} {a b c x y t : ℝ}


variable {q v : ℝ}

/-- At the removable singularity use the derivative of log at one. -/
theorem knot_continuous : ContinuousAt xi 1 := by
  have hd : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
  have hg : ContinuousAt
      (fun t => Real.exp (-(Function.update (fun x => (Real.log x - Real.log 1)/(x-1)) 1 1 t))) 1 :=
    Real.continuous_exp.continuousAt.comp hd.continuousAt_div.neg
  apply ContinuousAt.congr hg
  filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)] with q hq
  by_cases he : q = 1
  · subst q
    simp [xi]
  simp only [Function.update_of_ne he,Real.log_one,sub_zero,Pi.neg_apply,xi,if_neg he]
  rw [Real.rpow_def_of_pos hq,show 1-q = -(q-1) by ring]
  simp only [div_eq_mul_inv,inv_neg,mul_neg,one_mul]

theorem coefficient_continuous : ContinuousAt sharpC 1 :=
  (continuousAt_id.div knot_continuous (xi_mem zero_lt_one).1.ne').pow 2

theorem knot_sign (hq : 0 < q) (hn : q ≠ 1) : 0 < 1/q-1+Real.log q := by
  have h : 1/q ≠ 1 := by
    rw [ne_eq,div_eq_iff hq.ne',one_mul]
    exact hn.symm
  have he := Real.log_lt_sub_one_of_pos (one_div_pos.mpr hq) h
  rw [Real.log_div one_ne_zero hq.ne',Real.log_one] at he
  linarith

theorem coefficient_log (hq : 0 < q) (hu : q ≤ 1) :
    2*Real.log (1+q) < 2*q ∧ 2*q ≤ Real.log (sharpC q) := by
  constructor
  · linarith [Real.log_lt_sub_one_of_pos (show 0 < 1+q by positivity) (by linarith)]
  rcases hu.eq_or_lt with rfl|hu
  · rw [sharpC_one,Real.log_exp]
    norm_num
  have hden := sub_pos.mpr hu
  rw [sharpC,Real.log_pow,Real.log_div hq.ne' (xi_mem hq).1.ne',
    xi,if_neg hu.ne,Real.log_rpow hq]
  norm_num
  have h : q ≤ -q * Real.log q / (1-q) := by
    rw [le_div_iff₀ hden]
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) hq.le]
  have he : -q * Real.log q / (1-q) = Real.log q - 1/(1-q)*Real.log q := by
    field_simp
    ring
  rw [he,one_div] at h
  exact h

theorem two_index {D : ℝ → ℝ} (hd : Radius D) (hq : 0 < q) (hv : q < v)
    (he : radiusW D q = sharpC q * radiusH D q ^ 2)
    (he' : radiusW D v = sharpC v * radiusH D v ^ 2) :
    ∀ t ∈ Ioo (0:ℝ) 1, D t = 1-(1-mStar D q)*t := by
  obtain ⟨μ,hμ,hs,hz⟩ := hd.law
  obtain ⟨h,w⟩ := radius_moments hs hz hq
  obtain ⟨h',w'⟩ := radius_moments hs hz (hq.trans hv)
  rw [h,w] at he
  rw [h',w'] at he'
  have hx := (endpoints_iff_const hs hq).mp (two_exponents hs hq hv he he')
  intro t ht
  rw [hz t ht,hx t ht,mStar_eq hs hz hq,mul_comm t]

theorem two_index_closed {g : Geometry.Plane → ℝ} (hg : Geometry.Shape g)
    (hq : 0 < q) (hv : q < v)
    (he : radiusW (Geometry.radius g) q = sharpC q * radiusH (Geometry.radius g) q ^ 2)
    (he' : radiusW (Geometry.radius g) v = sharpC v * radiusH (Geometry.radius g) v ^ 2) :
    ∀ t ∈ Icc (0:ℝ) 1, Geometry.radius g t = 1-(1-mStar (Geometry.radius g) q)*t :=
  hg.extend (f:=fun t => 1-(1-mStar (Geometry.radius g) q)*t) (by ring) (by fun_prop)
    (two_index hg.radius_spec hq hv he he')

end Planar.JX
