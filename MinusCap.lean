import MinusBase

/-! A simultaneous hinge fit always satisfies the endpoint bound. If the
fitted endpoint were negative, the difference would have at most one sign
change, which is incompatible with the two orthogonality constraints. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar
variable {D : ℝ → ℝ} {q r H a c : ℝ}

theorem Prescribed.strict_H (hp : Prescribed D q r H) (hd : Radius D)
    (hq : 0 < q) (hh : 0 < H) : q*H < 1-r := by
  obtain ⟨μ,hμ,_,he⟩ := hd.law
  obtain ⟨h0,h1⟩ := hp.moments hq (nice_cdfL μ) he
  let g := fun t : ℝ => (q+1)*(q*t^(q-1)*cdfL μ t)-q*((q+1)*t^q*cdfL μ t)
  have hg : Integrable g unitM :=
    (((nice_cdfL μ).ir hq).const_mul _).sub (((nice_cdfL μ).ip hq).const_mul _)
  have hi : (∫ t, g t ∂unitM) = 1-r-q*H := by
    unfold g
    rw [integral_sub (((nice_cdfL μ).ir hq).const_mul _) (((nice_cdfL μ).ip hq).const_mul _),
      integral_const_mul,integral_const_mul]
    change (q+1)*rho q (cdfL μ) - q*piM q (cdfL μ) = 1-r-q*H
    rw [h0,h1]
    ring
  have hform (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      g t = (q*(q+1)*t^(q-1)*(1-t))*cdfL μ t := by
    unfold g
    rw [show t^q = t^(q-1)*t by rw [← Real.rpow_add_one ht.1.ne',sub_add_cancel]]
    ring
  have hpos (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < q*(q+1)*t^(q-1)*(1-t) :=
    mul_pos (mul_pos (mul_pos hq (by linarith)) (Real.rpow_pos_of_pos ht.1 _))
      (sub_pos.mpr ht.2)
  have hm : ∀ᵐ t ∂unitM, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hn : 0 ≤ᵐ[unitM] g := by
    filter_upwards [hm] with t ht
    change 0 ≤ g t
    rw [hform t ht]
    exact mul_nonneg (hpos t ht).le (cdfL_mem μ t).1
  rw [← sub_pos,← hi]
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun heq => ?_
  have hzero : ∀ᵐ t ∂unitM, cdfL μ t = 0 := by
    filter_upwards [hm,(integral_eq_zero_iff_of_nonneg_ae hn hg).mp heq.symm] with t ht he'
    change g t = 0 at he'
    rw [hform t ht] at he'
    exact (mul_eq_zero.mp he').resolve_left (hpos t ht).ne'
  have hi' := (pi_zero_iff hq (nice_cdfL μ) (fun t _ => (cdfL_mem μ t).1)).2.mpr hzero
  linarith only [hh,hi',hi,h1,heq,mul_pos hq hh]

theorem matched_cap (hd : Radius D) (hq : 0 < q) (ha : a ∈ Ioo (0:ℝ) 1)
    (hm : mStar D q = mStar (bent a c) q)
    (hm' : mStar D (q+1) = mStar (bent a c) (q+1)) : c*(1-a) ≤ 1 := by
  by_contra! hb
  obtain ⟨μ,hμ,_,he⟩ := hd.law
  let Z := fun t => cdfL μ t - c*hinge a t
  have hz := (nice_cdfL μ).sub ((nice_const c).mul (nice_hinge ha.1.le))
  have orth (v : ℝ) (hv : 0 < v) (h : mStar D v = mStar (bent a c) v) :
      rho v Z = 0 := by
    have hn := ((nice_const c).mul (nice_hinge ha.1.le))
    rw [mStar_via_rho (nice_cdfL μ) he hv,
      mStar_via_rho hn (fun _ ht => bent_eq _ _ ht.1) hv] at h
    unfold rho Z
    simp only [mul_sub]
    rw [integral_sub ((nice_cdfL μ).ir hv) (hn.ir hv)]
    exact sub_eq_zero.mpr (sub_right_injective h)
  have h0 := orth q hq hm
  have h1 : piM q Z = 0 := by
    have h := orth (q+1) (by linarith) hm'
    rwa [rho,add_sub_cancel_right] at h
  have hdif (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hat : a ≤ t) :
      t*Z t = 1-c*(t-a)-D t := by
    have e : t*(c*hinge a t) = c*(t-a) := by
      have e' := bent_eq a c ht.1
      rw [bent,max_eq_left (sub_nonneg.mpr hat)] at e'
      exact (sub_right_injective e').symm
    rw [he t ht,show Z t = cdfL μ t - c*hinge a t from rfl,mul_sub,e]
    ring
  have hs : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, x < y → Z x < 0 → Z y ≤ 0 := by
    intro x hx y hy hxy hx'
    have hax : a ≤ x := by
      by_contra! h
      unfold Z hinge at hx'
      rw [max_eq_right (sub_nonpos.mpr ((one_le_div hx.1).mpr h.le)),mul_zero,sub_zero] at hx'
      exact hx'.not_le (cdfL_mem μ x).1
    have hlin := mul_neg_of_pos_of_neg hx.1 hx'
    rw [hdif _ hx hax] at hlin
    apply nonpos_of_mul_nonpos_right _ hy.1
    rw [hdif _ hy (hax.trans hxy.le)]
    have hsl := hd.concave.slope_anti_adjacent ⟨hx.1.le,hx.2.le⟩
      (right_mem_Icc.mpr zero_le_one) hxy hy.2
    have hbound := (div_le_div_iff₀ (sub_pos.mpr hy.2) (sub_pos.mpr hxy)).mp hsl
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr hx.2)
    linarith only [hbound,mul_neg_of_pos_of_neg (sub_pos.mpr hy.2) hlin,
      mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hb),
      mul_nonneg (sub_nonneg.mpr hxy.le) hd.terminal]
  have haez := single_crossing_zero hq hz h0 h1 hs
  have hae : ∀ᵐ t ∂unitM, cdfL μ t = c*hinge a t :=
    haez.mono fun _ h => sub_eq_zero.mp h
  exact hb.not_le (cdfL_scale_bound ha (cdfL_ae_upgrade hinge_cont hae))

end Planar
