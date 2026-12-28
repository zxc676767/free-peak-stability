import RadiusAux

/-! The broken affine radius of Theorem 8.6. The algebraic formulas hold
even at a signed initial slope. Admissibility uses the nonnegative slope. -/
noncomputable section
open MeasureTheory Set
namespace Planar

def Dplus (p b t : ℝ) : ℝ :=
  1-p*t-((1-p)/(1-b))*max (t-b) 0

def zPlus (p b t : ℝ) : ℝ := p + ((1-p)/(1-b))*hinge b t

variable {p b t q : ℝ}

theorem Dplus_left (p : ℝ) (ht : t ≤ b) : Dplus p b t = 1-p*t := by
  rw [Dplus,max_eq_right (sub_nonpos.mpr ht),mul_zero,sub_zero]

theorem Dplus_right (p : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) (ht : b ≤ t) :
    Dplus p b t = (p+(1-p)/(1-b))*(1-t) := by
  rw [Dplus,max_eq_left (sub_nonneg.mpr ht)]
  have hn := (sub_pos.mpr hb.2).ne'
  field_simp
  ring

theorem Dplus_initial (p : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) : Dplus p b 0 = 1 := by
  simp [Dplus_left p hb.1.le]

theorem Dplus_terminal (p : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) : Dplus p b 1 = 0 := by
  simp [Dplus_right p hb hb.2.le]

theorem Dplus_continuous (p b : ℝ) : Continuous (Dplus p b) := by
  unfold Dplus
  fun_prop

theorem Dplus_radius (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    Radius (Dplus p b) := by
  have hk := div_pos (sub_pos.mpr hp.2) (sub_pos.mpr hb.2)
  have h := bent_radius hb hk (by
    rw [div_mul_cancel₀ _ (sub_pos.mpr hb.2).ne']
    exact sub_le_self _ hp.1)
  refine ⟨⟨convex_Icc _ _, ?_⟩, Dplus_initial p hb, (Dplus_terminal p hb).ge, ?_⟩
  · intro x hx y hy a c ha hc hac
    have he := h.concave.2 hx hy ha hc hac
    simp only [smul_eq_mul,bent,Dplus] at he ⊢
    linarith only [he]
  · intro t ht
    exact (sub_le_self _ (mul_nonneg hk.le (le_max_right _ _))).trans
      (sub_le_self _ (mul_nonneg hp.1 ht.1.le))

theorem Dplus_as_z (p b : ℝ) (ht : 0 < t) : Dplus p b t = 1-t*zPlus p b t := by
  have h := bent_eq b ((1-p)/(1-b)) ht
  unfold bent at h
  unfold Dplus zPlus
  linarith only [h]

theorem zPlus_left (p : ℝ) (ht : 0 < t) (htb : t ≤ b) : zPlus p b t = p := by
  rw [zPlus, hinge, max_eq_right (sub_nonpos.mpr ((one_le_div ht).mpr htb)), mul_zero, add_zero]

theorem zPlus_nice (p : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) : Nice (zPlus p b) := by
  have e : zPlus p b = fun t => p - (-((1-p)/(1-b)))*hinge b t := by
    funext t
    unfold zPlus
    ring
  rw [e]
  exact (nice_const p).sub ((nice_const _).mul (nice_hinge hb.1.le))

/-- A signed version of the radius moment identity. -/
theorem mStar_via_rho {D z : ℝ → ℝ} (hz : Nice z)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, D t = 1-t*z t) (hq : 0 < q) :
    mStar D q = 1-rho q z := by
  rw [show 1-rho q z = rho q (fun _ => 1)-rho q z by rw [rho_one hq],
    mStar, ← integral_const_mul]
  unfold rho
  rw [← integral_sub (nice_one.ir hq) (hz.ir hq)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  change q*(t^(q-2)*(D t-1+t)) = q*t^(q-1)*1-q*t^(q-1)*z t
  rw [he t ht,show q-1=q-2+1 by ring, Real.rpow_add_one ht.1.ne']
  ring

theorem mStar_plus_rho (p : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) (hq : 0 < q) :
    mStar (Dplus p b) q = 1-rho q (zPlus p b) :=
  mStar_via_rho (zPlus_nice p hb) (fun _ ht => Dplus_as_z p b ht.1) hq

end Planar

