import Gap
noncomputable section
open MeasureTheory Set Filter
namespace Planar
variable {q : ℝ} {z : ℝ → ℝ}

/-- Centering after removing the comparison hinge. -/
def residual (q l : ℝ) (z : ℝ → ℝ) (t : ℝ) :=
  z t - l * hinge (xi q) t - (rho q z - l * rho q (hinge (xi q)))

theorem residual_nice (hq : 0 < q) (hz : Nice z) (l : ℝ) : Nice (residual q l z) :=
  (hz.sub ((nice_const l).mul (nice_hinge (xi_mem hq).1.le))).sub (nice_const _)

theorem projection_algebra (u k e d a b s l : ℝ)
    (hk : u = 1-k) (he : e-d = l*s) :
    a - d^2 - l*(e-d) =
      (a - 2*l*b + l^2*((u+s)-k*u) - 2*(d-l*u)*(e-l*(u+s)) + (d-l*u)^2)
      + 2*l*(b-e+k*d) := by
  rw [show e = d + l*s by linarith, hk]
  ring

theorem sharp_cancel (hq : 0 < q) : sharpC q * (xi q / q)^2 = 1 := by
  have hx := (xi_mem hq).1
  rw [sharpC, ← mul_pow]
  field_simp

/-- Eq. (8.7), in the stronger form for bounded measurable functions. -/
theorem gap_identity (hq : 0 < q) (hz : Nice z) (l : ℝ)
    (hl : l = sharpC q * (piM q z - rho q z)) :
    piM q (fun t => z t ^ 2) - rho q z ^ 2 - sharpC q * (piM q z - rho q z)^2 =
    piM q (fun t => residual q l z t ^ 2) + 2*l*contact q (xi q) z := by
  have hx := (xi_mem hq).1.le
  have hn := nice_hinge hx
  have h := (nice_const l).mul hn
  have hh : piM q z - rho q z = l*(xi q/q)^2 := by
    rw [hl, mul_right_comm, sharp_cancel hq, one_mul]
  have hh' : sharpC q * (piM q z - rho q z)^2 = l*(piM q z - rho q z) := by
    rw [hl]; ring
  unfold residual
  rw [pi_center hq (hz.sub h), pi_sq_sub hq hz hn, pi_sub hq hz h, pi_mul,
      hsq hq hx, (contact_eval hq hx hz).2, pi_hinge hq, hh']
  exact projection_algebra _ _ _ _ _ _ _ _ (rho_hinge hq) hh

theorem profile_sharp (hq : 0 < q) (hz : Nice z)
    (hn : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ z t) (he : 0 ≤ piM q z - rho q z) :
    sharpC q * (piM q z - rho q z)^2 ≤ piM q (fun t => z t^2) - rho q z ^ 2 := by
  let l := sharpC q * (piM q z - rho q z)
  have hl : 0 ≤ l := mul_nonneg (sharp_pos hq).le he
  apply sub_nonneg.mp
  rw [gap_identity hq hz l rfl]
  exact add_nonneg (pi_zero_iff hq (residual_nice hq hz l).sq (fun _ _ => sq_nonneg _)).1
    (mul_nonneg (mul_nonneg (by norm_num) hl)
      (contact_nonneg hq (xi_mem hq).1.le hz hn).1)

theorem profile_eq_ae (hq : 0 < q) (hz : Nice z)
    (hn : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ z t) (he : 0 < piM q z - rho q z)
    (heq : piM q (fun t => z t^2) - rho q z ^ 2 = sharpC q * (piM q z - rho q z)^2) :
    ∀ᵐ t ∂unitM, z t = sharpC q * (piM q z - rho q z) * hinge (xi q) t := by
  let l := sharpC q * (piM q z - rho q z)
  have hl : 0 < l := mul_pos (sharp_pos hq) he
  have hv := pi_zero_iff hq (residual_nice hq hz l).sq (fun _ _ => sq_nonneg _)
  have hc := contact_nonneg hq (xi_mem hq).1.le hz hn
  have h := gap_identity hq hz l rfl
  rw [heq, sub_self] at h
  obtain ⟨hu,hd⟩ := (add_eq_zero_iff_of_nonneg hv.1
    (mul_nonneg (mul_pos (by norm_num) hl).le hc.1)).mp h.symm
  have hu' := hv.2.mp hu
  have hd' := hc.2.mp ((mul_eq_zero.mp hd).resolve_left (mul_pos (by norm_num) hl).ne')
  have hx := xi_mem hq
  have hh : ∃ t ∈ Ioo (0:ℝ) (xi q), residual q l z t ^ 2 = 0 ∧ back (xi q) t * z t = 0 := by
    haveI : NeZero (volume.restrict (Ioo (0:ℝ) (xi q))) :=
      ⟨by rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith [hx.1])).ne'⟩
    have hm : volume.restrict (Ioo (0:ℝ) (xi q)) ≤ unitM :=
      Measure.restrict_mono (Ioo_subset_Ioo le_rfl hx.2.le) le_rfl
    exact ((ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := xi q))).and
      ((hu'.and hd').filter_mono (ae_mono hm))).exists
  obtain ⟨t,ht,hr,hz0⟩ := hh
  have hhg : 1 < xi q / t := (one_lt_div ht.1).mpr ht.2
  have hb : 0 < back (xi q) t := lt_max_of_lt_left (sub_pos.mpr hhg)
  have hzt := (mul_eq_zero.mp hz0).resolve_left hb.ne'
  have hit : hinge (xi q) t = 0 := max_eq_right (sub_nonpos.mpr hhg.le)
  have hm : rho q z - l * rho q (hinge (xi q)) = 0 := by
    simpa only [residual, hzt, hit, mul_zero, sub_zero, zero_sub, neg_eq_zero] using (sq_eq_zero_iff.mp hr)
  filter_upwards [hu'] with y hy
  exact sub_eq_zero.mp (by simpa only [residual, hm, sub_zero] using sq_eq_zero_iff.mp hy)

end Planar
