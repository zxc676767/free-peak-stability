import Plus

/-! Truncated power integrals and the exact comparison moment. In particular
the knot formula for the first moment is valid before the sign of p is known. -/
noncomputable section
open MeasureTheory Set
namespace Planar
open Delta

def tailPow (q b : ℝ) : ℝ := ∫ t in b..(1 : ℝ), t^(q-2)

variable {p b q : ℝ}

theorem tailPow_one (hb : b ∈ Ioo (0:ℝ) 1) : tailPow 1 b = -Real.log b := by
  rw [tailPow,show (1:ℝ)-2 = -1 by norm_num]
  simp_rw [Real.rpow_neg_one]
  rw [integral_inv_of_pos hb.1 zero_lt_one, Real.log_div one_ne_zero hb.1.ne',
    Real.log_one, zero_sub]

theorem tailPow_ne (hb : b ∈ Ioo (0:ℝ) 1) (hq : q ≠ 1) :
    tailPow q b = (1 - b^(q-1))/(q-1) := by
  rw [tailPow,integral_rpow (Or.inr ⟨by intro e; apply hq; linarith,
    not_mem_uIcc_of_lt hb.1 zero_lt_one⟩),show q-2+1 = q-1 by ring, Real.one_rpow]

theorem tailPow_next (hb : b ∈ Ioo (0:ℝ) 1) (hq : 0 < q) :
    tailPow (q+1) b = (1-b^q)/q := by
  rw [tailPow_ne hb (by linarith : q+1 ≠ 1),add_sub_cancel_right]

theorem tailPow_link (q : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) :
    (q-1)*(b*tailPow q b) = b-b^q := by
  by_cases h : q = 1
  · simp [h]
  rw [tailPow_ne hb h, Real.rpow_sub_one hb.1.ne']
  have h₀ := hb.1.ne'
  have h₁ := sub_ne_zero.mpr h
  field_simp
  ring

theorem rho_hinge_all (hb : b ∈ Ioo (0:ℝ) 1) (hq : 0 < q) :
    rho q (hinge b) = 1-b-b*tailPow q b := by
  have h₀ := not_mem_uIcc_of_lt hb.1 zero_lt_one
  have h₁ : IntervalIntegrable (fun t : ℝ => t^(q-1)) volume b 1 :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h₀)
  have h₂ : IntervalIntegrable (fun t : ℝ => t^(q-2)) volume b 1 :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h₀)
  let f := fun t : ℝ => q*(t^(q-1)-b*t^(q-2))
  calc
    _ = ∫ t in Ioo (0:ℝ) 1, (Ioo b 1).indicator f t := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      change q*t^(q-1)*hinge b t = (Ioo b 1).indicator f t
      by_cases h : b < t
      · rw [Set.indicator_of_mem (show t ∈ Ioo b 1 from ⟨h,ht.2⟩)]
        unfold hinge f
        rw [max_eq_left (sub_nonneg.mpr ((div_le_one ht.1).mpr h.le)),
          show q-2 = q-1-1 by ring, Real.rpow_sub_one ht.1.ne' (q-1)]
        ring
      · rw [Set.indicator_of_not_mem (show t ∉ Ioo b 1 from fun e => h e.1),
          hinge,max_eq_right (sub_nonpos.mpr ((one_le_div ht.1).mpr (le_of_not_gt h))),
          mul_zero]
    _ = ∫ t in b..(1 : ℝ), f t := by
      rw [setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr
        (show Ioo b (1:ℝ) ⊆ Ioo 0 1 from fun _ h => ⟨hb.1.trans h.1,h.2⟩),
        intervalIntegral.integral_of_le hb.2.le,integral_Ioc_eq_integral_Ioo]
    _ = _ := by
      unfold f
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub h₁ (h₂.const_mul _),
        intervalIntegral.integral_const_mul,← tailPow,
        integral_rpow (Or.inl (by linarith : -1 < q-1)), sub_add_cancel, Real.one_rpow,
        mul_sub, mul_div_cancel₀ _ hq.ne']
      linarith only [tailPow_link q hb]

theorem pi_hinge_all (hb : b ∈ Ioo (0:ℝ) 1) (hq : 0 < q) :
    piM q (hinge b) = 1-b-b*((1-b^q)/q) := by
  have h := rho_hinge_all hb (by linarith : 0 < q+1)
  rw [tailPow_next hb hq, rho, add_sub_cancel_right] at h
  exact h

theorem rho_zPlus (p : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) (hq : 0 < q) :
    rho q (zPlus p b) = 1-((1-p)/(1-b))*(b*tailPow q b) := by
  let k := (1-p)/(1-b)
  have hi := (nice_const p).ir hq
  have hj := ((nice_const k).mul (nice_hinge hb.1.le)).ir hq
  have h₀ : rho q (zPlus p b) = rho q (fun _ => p) + rho q (fun t => k*hinge b t) := by
    unfold rho zPlus
    simp only [mul_add]
    exact integral_add hi hj
  have hc : rho q (fun _ => p) = p := by
    simpa only [mul_one, rho_one hq] using rho_mul q p (fun _ => 1)
  rw [h₀,hc,rho_mul,rho_hinge_all hb hq]
  unfold k
  have hn := (sub_pos.mpr hb.2).ne'
  field_simp
  ring

theorem mStar_plus (p : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) (hq : 0 < q) :
    mStar (Dplus p b) q = ((1-p)/(1-b))*(b*tailPow q b) := by
  rw [mStar_plus_rho p hb hq,rho_zPlus p hb hq,sub_sub_cancel]

theorem pi_zPlus_sq (p : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) (hq : 0 < q) :
    let k := (1-p)/(1-b)
    piM q (fun t => zPlus p b t ^ 2) = p^2+2*p*k*piM q (hinge b) +
      k^2*(piM q (hinge b)-b*(q+1)/q*rho q (hinge b)) := by
  let k := (1-p)/(1-b)
  have e : zPlus p b = fun t => p - (-k)*hinge b t := by
    funext t
    unfold zPlus k
    ring
  have h : piM q (fun t => hinge b t * p) = p*piM q (hinge b) := by
    simp_rw [mul_comm _ p]
    exact pi_mul q p _
  have hc : piM q (fun _ => p^2) = p^2 := by
    simpa only [mul_one, piM_one hq] using pi_mul q (p^2) (fun _ => 1)
  rw [e, pi_sq_sub hq (nice_const p) (nice_hinge hb.1.le), h, hc, hsq hq hb.1.le]
  dsimp only [k]
  ring


/-- The normalized moment of any height law realizing Dplus. -/
theorem Dplus_P {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (_hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) (h : Profile (Dplus p b) ν)
    (hq : 0 < q) : P ν q = shape p b q := by
  obtain ⟨μ,hμ,hs,he,hm,ht⟩ := h.representation
  have hz (t : ℝ) (ht' : t ∈ Ioo (0:ℝ) 1) : cdfL μ t = zPlus p b t := by
    apply mul_left_cancel₀ ht'.1.ne'
    linarith only [he t ht',Dplus_as_z p b ht'.1]
  have hw : momW μ q = piM q (fun t => zPlus p b t ^ 2) - rho q (zPlus p b)^2 := by
    rw [← layer_W hs hq, rho_congr q hz,
      pi_congr q (fun t ht => congrArg (fun x : ℝ => x^2) (hz t ht))]
  have e := U_gap μ q
  rw [← ht q hq,← hm q hq,mStar_plus p hb hq,hw] at e
  have hn := (sub_pos.mpr hb.2).ne'
  have hd : b^q = b - (q-1)*(b*tailPow q b) := by linarith only [tailPow_link q hb]
  apply (show P ν q = U q (((1-p)/(1-b))*(b*tailPow q b)) -
      q*(1-q)*(piM q (fun t => zPlus p b t ^ 2) - rho q (zPlus p b)^2)/2 by
      linarith only [e]).trans
  rw [rho_zPlus p hb hq, pi_zPlus_sq p hb hq, pi_hinge_all hb hq, rho_hinge_all hb hq]
  unfold U shape
  dsimp only
  rw [hd]
  field_simp
  ring

end Planar

