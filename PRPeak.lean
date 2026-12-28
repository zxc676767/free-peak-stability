import PRCuts

/-! With equal volumes of the three bodies, equality propagates to
the supremal volumes of sections perpendicular to a prescribed axis. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.PR
open ND Dimension
variable {n : ℕ} {K L S : Set (Split n)} {x y t a b c : ℝ}
variable {u v : ℝ}

private theorem recip_strict (ha : 0 < a) (hb : 0 < b) (he : a+b=1)
    (hu : 0 < u) (hv : 0 < v) (hd : u ≠ v) :
    1/(a*u+b*v) < a*(1/u)+b*(1/v) := by
  rw [div_lt_iff₀ (weight_pos hu hv ha.le hb.le he)]
  have hi : (a*(1/u)+b*(1/v))*(a*u+b*v) = 1 + a*b*(u-v)^2/(u*v) := by
    rw [show b = 1-a by linarith]
    field_simp
    ring
  rw [hi]
  exact lt_add_of_pos_right _ (div_pos (mul_pos (mul_pos ha hb)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))) (mul_pos hu hv))

private theorem recip_power (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (he : a+b=1)
    (hu : 0 < u) (hv : 0 < v) (hd : u ≠ v) (hx : 0 < x) :
    x/(a*u+b*v)^n < a*(x/u^n)+b*(x/v^n) := by
  have hp := recip_strict ha hb he hu hv hd
  have hp' := pow_lt_pow_left₀ hp (one_div_pos.mpr
    (weight_pos hu hv ha.le hb.le he)).le hn.ne'
  have hj := (convexOn_pow (𝕜:=ℝ) n).2
    (show 1/u ∈ Ici 0 from (one_div_pos.mpr hu).le)
    (show 1/v ∈ Ici 0 from (one_div_pos.mpr hv).le) ha.le hb.le he
  simp only [smul_eq_mul] at hj
  have h := mul_lt_mul_of_pos_left (hp'.trans_le hj) hx
  rw [div_pow,div_pow,div_pow,one_pow] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem equal_volume (hn : 0 < n) (hk : IsCompact K) (hl : IsCompact L) (hs : IsCompact S)
    (vk : Convex ℝ K) (vl : Convex ℝ L) (vs : Convex ℝ S) (hp : 0 < volume.real K)
    (ha : 0 < a) (hb : 0 < b) (he : a+b=1)
    (hm : ∀ x ∈ K, ∀ y ∈ L, a • x+b • y ∈ S) (hv : volume.real K = volume.real L) :
    volume.real K ≤ volume.real S ∧
      (volume.real S ≤ volume.real K → peak K = peak L) := by
  have pk := peak_pos hk hp
  have pl := peak_pos hl (hp.trans_eq hv)
  have hu := Real.rpow_pos_of_pos pk ((n:ℝ)⁻¹)
  have hw := Real.rpow_pos_of_pos pl ((n:ℝ)⁻¹)
  have ek := Real.rpow_inv_natCast_pow pk.le hn.ne'
  have el := Real.rpow_inv_natCast_pow pl.le hn.ne'
  have hi := layer_mix hn (all_dimensions hn) hk hl hs vk vl vs ha.le hb.le he hm
    hu hw ek el
  have ht := ND.step hn (all_dimensions hn) hk hl hs vk vl vs hp (hp.trans_eq hv)
    ha.le hb.le he hm
  rw [← hv,← add_mul,he,one_mul] at ht
  refine ⟨(Real.rpow_le_rpow_iff measureReal_nonneg measureReal_nonneg
    (by positivity : 0 < 1/((n+1:ℕ):ℝ))).mp ht,?_⟩
  intro hle
  by_contra hd
  have hd' : peak K ^ (n:ℝ)⁻¹ ≠ peak L ^ (n:ℝ)⁻¹ := by
    intro e
    exact hd (ek.symm.trans ((congrArg (fun r : ℝ => r^n) e).trans el))
  rw [← hv] at hi
  exact not_le.mpr (recip_power hn ha hb he hu hw hd' hp)
    (hi.trans (div_le_div_of_nonneg_right hle (pow_nonneg (weight_pos hu hw ha.le hb.le he).le _)))

end Planar.PR