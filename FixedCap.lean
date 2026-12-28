import FixedRatio

/-! The endpoint of the admissible range at fixed r. The quantity
d(a)/(1-a) is strictly decreasing, including at a=0. -/
noncomputable section
open MeasureTheory Set
namespace Planar

variable {a q r y : ℝ}

def hingeCap (q a : ℝ) := rho q (hinge a) / (1-a)

theorem hingeCap_cont (hq : 0 < q) :
    ContinuousOn (hingeCap q) (Ico (0:ℝ) 1) :=
  (rho_hinge_cont hq).div (continuousOn_const.sub continuousOn_id)
    (fun _ hx => (sub_pos.mpr hx.2).ne')

theorem hingeCap_strict (hq : 0 < q) :
    StrictAntiOn (hingeCap q) (Ico (0:ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) (hingeCap_cont hq) ?_
  intro x hx
  rw [interior_Ico] at hx
  have h := (rho_hinge_deriv hq hx).div ((hasDerivAt_id' x).const_sub 1)
    (sub_pos.mpr hx.2).ne'
  unfold hingeCap
  rw [h.deriv,rho_hinge_tail hq hx]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (sub_pos.mpr hx.2))
  linarith only [mul_pos hq (sub_pos.mpr (tailPow_drop q hx))]

theorem hingeCap_limit_bound (hq : 0 < q) (ha : a ∈ Ioo (0:ℝ) 1) :
    hingeCap q a < 1 - a ^ q := by
  rw [hingeCap,rho_hinge_tail hq ha,div_lt_iff₀ (sub_pos.mpr ha.2),
    show 1-a^q = q * tailPow (q+1) a by rw [tailPow_next ha hq,mul_div_cancel₀ _ hq.ne']]
  linarith only [mul_pos (mul_pos hq ha.1) (sub_pos.mpr (tailPow_drop q ha))]

theorem fixed_cutoff_unique (hq : 0 < q) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃! y : ℝ, y ∈ Ioo (0:ℝ) 1 ∧ hingeCap q y = 1-r := by
  let b := r ^ (1/q)
  have hb : b ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hr.1 _, Real.rpow_lt_one hr.1.le hr.2 (one_div_pos.mpr hq)⟩
  have hl := hingeCap_limit_bound hq hb
  have hu' : b^q = r := by
    rw [show b = r ^ (1/q) from rfl,one_div,Real.rpow_inv_rpow hr.1.le hq.ne']
  have hs : Icc (0:ℝ) b ⊆ Ico 0 1 := fun _ hx => ⟨hx.1,hx.2.trans_lt hb.2⟩
  have he : hingeCap q 0 = 1 := by rw [hingeCap,rho_hinge_zero hq,sub_zero,div_one]
  obtain ⟨a,ha,he'⟩ := intermediate_value_Ioo' hb.1.le ((hingeCap_cont hq).mono hs)
    (show 1-r ∈ Ioo (hingeCap q b) (hingeCap q 0) from
      ⟨by linarith only [hl,hu'],by linarith only [hr.1,he]⟩)
  refine ⟨a,⟨⟨ha.1,ha.2.trans hb.2⟩,he'⟩,?_⟩
  intro x hx
  exact (hingeCap_strict hq).injOn ⟨hx.1.1.le,hx.1.2⟩
    ⟨ha.1.le,ha.2.trans hb.2⟩ (hx.2.trans he'.symm)

theorem fixed_cap_iff (hq : 0 < q) (hy : y ∈ Ioo (0:ℝ) 1) (he : hingeCap q y = 1-r)
    (ha : a ∈ Ioo (0:ℝ) 1) :
    (1-r)/rho q (hinge a) * (1-a) ≤ 1 ↔ a ≤ y := by
  rw [div_mul_eq_mul_div,div_le_one (rho_hinge_all_pos hq ha),
    ← le_div_iff₀ (sub_pos.mpr ha.2), ← he]
  have ha' : a ∈ Ico (0:ℝ) 1 := ⟨ha.1.le,ha.2⟩
  have hy' : y ∈ Ico (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  exact ⟨fun h => le_of_not_gt fun e => ((hingeCap_strict hq) hy' ha' e).not_le h,
    (hingeCap_strict hq).antitoneOn ha' hy'⟩

theorem fixed_threshold (hq : 0 < q) (hy : y ∈ Ioo (0:ℝ) 1) (he : hingeCap q y = 1-r) :
    xi q ≤ y ↔ xi q / (q*(1-xi q)) ≤ r := by
  rw [← fixed_cap_iff hq hy he (xi_mem hq),div_mul_eq_mul_div,div_le_one (rho_hinge_pos hq),
    div_le_iff₀ (mul_pos hq (sub_pos.mpr (xi_mem hq).2)),rho_hinge hq,le_sub_comm,
    div_le_iff₀ hq]
  constructor <;> intro h <;> linarith only [h]

end Planar
