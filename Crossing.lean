import Plus

/-! Two orthogonal moments rule out a single change of sign. The final
application proves that a matched comparison radius has nonnegative
initial slope parameter, even if constructed by signed moment formulas. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar

variable {q p b : ℝ} {Z D : ℝ → ℝ}

theorem crossing_point (hm : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1,
    x < y → Z x < 0 → Z y ≤ 0) :
    ∃ c : ℝ, ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ (c-t)*Z t := by
  let S := insert (1:ℝ) {x | x ∈ Ioo (0:ℝ) 1 ∧ Z x < 0}
  have hn : S.Nonempty := ⟨1, mem_insert _ _⟩
  have hb : BddBelow S := by
    refine ⟨0,fun x hx => ?_⟩
    rcases hx with h|h
    · rw [h]; exact zero_le_one
    · exact h.1.1.le
  refine ⟨sInf S,fun t ht => ?_⟩
  rcases lt_trichotomy t (sInf S) with h|h|h
  · refine mul_nonneg (sub_nonneg.mpr h.le) (le_of_not_gt fun he => ?_)
    exact (not_le_of_gt h) (csInf_le hb (show t ∈ S from Or.inr ⟨ht,he⟩))
  · rw [h,sub_self,zero_mul]
  · obtain ⟨x,hx,hxt⟩ := exists_lt_of_csInf_lt hn h
    rcases hx with hx|hx
    · exact ((not_le_of_gt ht.2) (hx ▸ hxt.le)).elim
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) (hm x hx.1 t ht hxt hx.2)

theorem single_crossing_zero (hq : 0 < q) (hz : Nice Z)
    (h₀ : rho q Z = 0) (h₁ : piM q Z = 0)
    (hm : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, x < y → Z x < 0 → Z y ≤ 0) :
    ∀ᵐ t ∂unitM, Z t = 0 := by
  obtain ⟨c,hc⟩ := crossing_point hm
  let g := fun t : ℝ => c*(q*t^(q-1)*Z t) - (q/(q+1))*((q+1)*t^q*Z t)
  have hi : Integrable g unitM := ((hz.ir hq).const_mul c).sub ((hz.ip hq).const_mul _)
  have he : (∫ t, g t ∂unitM) = 0 := by
    unfold g
    rw [integral_sub ((hz.ir hq).const_mul c) ((hz.ip hq).const_mul _),
      integral_const_mul,integral_const_mul,show (∫ t, q*t^(q-1)*Z t ∂unitM) = 0 from h₀,
      show (∫ t, (q+1)*t^q*Z t ∂unitM) = 0 from h₁]
    ring
  have hg (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      g t = (q*t^(q-1))*((c-t)*Z t) := by
    unfold g
    have hq' : 0 < q+1 := by linarith
    rw [show t^q = t^(q-1)*t by rw [← Real.rpow_add_one ht.1.ne',sub_add_cancel]]
    field_simp
    ring
  have ht : ∀ᵐ t ∂unitM, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hp : 0 ≤ᵐ[unitM] g := by
    filter_upwards [ht] with t h
    change 0 ≤ g t
    rw [hg t h]
    exact mul_nonneg (mul_nonneg hq.le (Real.rpow_nonneg h.1.le _)) (hc t h)
  have hne : ∀ᵐ t ∂unitM, t ≠ c := by rw [ae_iff]; simp
  filter_upwards [ht,hne,(integral_eq_zero_iff_of_nonneg_ae hp hi).mp he] with t h hn he'
  change g t = 0 at he'
  rw [hg t h] at he'
  have hpos := mul_pos hq (Real.rpow_pos_of_pos h.1 (q-1))
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hpos.ne')).resolve_left
    (sub_ne_zero.mpr hn.symm)

/-- A concave radius that overtakes the final linear piece stays above it. -/
theorem plus_terminal_bound (p : ℝ) (hd : Radius D) (hb : b ∈ Ioo (0:ℝ) 1)
    {x y : ℝ} (hbx : b ≤ x) (hxy : x < y) (hy : y < 1) :
    Dplus p b y - D y ≤ ((1-y)/(1-x))*(Dplus p b x - D x) := by
  have hx : x ∈ Ioo (0:ℝ) 1 := ⟨hb.1.trans_le hbx,hxy.trans hy⟩
  let u := (1-y)/(1-x)
  let v := (y-x)/(1-x)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hx.2.le)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr hx.2.le)
  have hn := (sub_pos.mpr hx.2).ne'
  have huv : u+v = 1 := by unfold u v; field_simp
  have hpt : u*x+v*1 = y := by unfold u v; field_simp; ring
  have he := hd.concave.2 (show x ∈ Icc (0:ℝ) 1 from ⟨hx.1.le,hx.2.le⟩)
    (right_mem_Icc.mpr zero_le_one) hu hv huv
  simp only [smul_eq_mul,hpt] at he
  have he' : Dplus p b y = u * Dplus p b x := by
    rw [Dplus_right p hb (hbx.trans hxy.le),Dplus_right p hb hbx]
    unfold u
    field_simp
    ring
  rw [he']
  change u * Dplus p b x - D y ≤ u * (Dplus p b x - D x)
  linarith only [he, mul_nonneg hv hd.terminal]

theorem plus_terminal_sign (hd : Radius D) (hb : b ∈ Ioo (0:ℝ) 1)
    {x y : ℝ} (hbx : b ≤ x) (hxy : x < y) (hy : y < 1)
    (h : Dplus p b x - D x ≤ 0) : Dplus p b y - D y ≤ 0 :=
  (plus_terminal_bound p hd hb hbx hxy hy).trans (mul_nonpos_of_nonneg_of_nonpos
    (div_pos (sub_pos.mpr hy) (sub_pos.mpr (hxy.trans hy))).le h)

theorem plus_terminal_strict (hd : Radius D) (hb : b ∈ Ioo (0:ℝ) 1)
    {x y : ℝ} (hbx : b ≤ x) (hxy : x < y) (hy : y < 1)
    (h : Dplus p b x - D x < 0) : Dplus p b y - D y < 0 :=
  (plus_terminal_bound p hd hb hbx hxy hy).trans_lt (mul_neg_of_pos_of_neg
    (div_pos (sub_pos.mpr hy) (sub_pos.mpr (hxy.trans hy))) h)

theorem matched_slope_nonneg (hd : Radius D) (hq : 0 < q) (hb : b ∈ Ioo (0:ℝ) 1)
    (h₀ : mStar D q = mStar (Dplus p b) q)
    (h₁ : mStar D (q+1) = mStar (Dplus p b) (q+1)) : 0 ≤ p := by
  by_contra! hp
  obtain ⟨μ,hμ,hs,he⟩ := hd.law
  let Z := fun t => cdfL μ t - zPlus p b t
  have hz : Nice Z := (nice_cdfL μ).sub (zPlus_nice p hb)
  have horth (v : ℝ) (hv : 0 < v) (h : mStar D v = mStar (Dplus p b) v) :
      rho v Z = 0 := by
    rw [mStar_via_rho (nice_cdfL μ) he hv, mStar_plus_rho p hb hv] at h
    unfold rho Z
    simp only [mul_sub]
    rw [integral_sub ((nice_cdfL μ).ir hv) ((zPlus_nice p hb).ir hv)]
    change rho v (cdfL μ) - rho v (zPlus p b) = 0
    linarith only [h]
  have hr := horth q hq h₀
  have hi : piM q Z = 0 := by
    have h := horth (q+1) (by linarith) h₁
    rw [rho,add_sub_cancel_right] at h
    exact h
  have hl (t : ℝ) (ht : 0 < t) (htb : t ≤ b) : 0 < Z t := by
    unfold Z
    rw [zPlus_left p ht htb]
    exact sub_pos.mpr (hp.trans_le (cdfL_mem μ t).1)
  have hdif (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : t * Z t = Dplus p b t - D t := by
    rw [he t ht,Dplus_as_z p b ht.1]
    unfold Z
    ring
  have hm : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, x < y → Z x < 0 → Z y ≤ 0 := by
    intro x hx y hy hxy hx'
    have hbx : b ≤ x := le_of_not_gt (fun h => (not_le_of_gt hx') (hl x hx.1 h.le).le)
    have h : Dplus p b x ≤ D x := by
      rw [← sub_nonpos,← hdif x hx]
      exact mul_nonpos_of_nonneg_of_nonpos hx.1.le hx'.le
    apply nonpos_of_mul_nonpos_right _ hy.1
    rw [hdif y hy]
    exact plus_terminal_sign hd hb hbx hxy hy.2 (sub_nonpos.mpr h)
  have ha := single_crossing_zero hq hz hr hi hm
  have hn : unitM (Ioo (0:ℝ) b) = 0 :=
    measure_mono_null (fun t ht => (hl t ht.1 ht.2.le).ne') (ae_iff.mp ha)
  unfold unitM at hn
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left
    (Ioo_subset_Ioo le_rfl hb.2.le), Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hn
  exact (not_le_of_gt hb.1) (by linarith)

end Planar

