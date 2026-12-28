import HDGamma

/-! The upper log-concave law after translation by c is the upper
truncation of the gamma distribution with shape n+1. -/
noncomputable section
open MeasureTheory Set
namespace Planar.HD
open BP
variable {c : ℝ} {n : ℕ}

theorem upper_shift (n k : ℕ) (c : ℝ) :
    moment n (BP.high 0 c) k =
      Real.exp c * ∫ x in Ioi c, w n x * (x-c)^k := by
  rw [← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self _ c,← integral_const_mul]
  unfold moment
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  simp only [indicator,mem_Ioi,lt_add_iff_pos_right]
  split
  · simp only [BP.high,Ref.T,↓reduceIte,w,add_sub_cancel_left]
    rw [add_comm t c,← mul_assoc,← mul_assoc,← Real.exp_add]
    ring_nf
  · rw [mul_zero]

theorem upper_lift_zero (n : ℕ) (c : ℝ) :
    moment n (BP.high 0 c) 0 = Real.exp c * H n c := by
  simp [upper_shift,H]

theorem upper_lift_one (n : ℕ) (hc : 0 ≤ c) :
    moment n (BP.high 0 c) 1 = Real.exp c * (H (n+1) c - c * H n c) := by
  have he (x : ℝ) : w n x * (x-c)^1 = w (n+1) x - c * w n x := by rw [w_exp];ring
  simp_rw [upper_shift,he]
  rw [integral_sub (w_int_H _ hc) ((w_int_H _ hc).const_mul _),integral_const_mul]
  rfl

theorem upper_lift_two (n : ℕ) (hc : 0 ≤ c) :
    moment n (BP.high 0 c) 2 =
      Real.exp c * (H (n+2) c - 2*c * H (n+1) c + c^2 * H n c) := by
  have he (x : ℝ) : w n x * (x-c)^2 = w (n+2) x - 2*c * w (n+1) x + c^2 * w n x := by
    rw [w_exp (n+1),w_exp n]; ring
  have hi : IntegrableOn (fun x => w (n+2) x - 2*c*w (n+1) x) (Ioi c) :=
    (w_int_H _ hc).sub ((w_int_H _ hc).const_mul _)
  simp_rw [upper_shift,he]
  rw [integral_add hi ((w_int_H _ hc).const_mul _),
    integral_sub (w_int_H _ hc) ((w_int_H _ hc).const_mul _),integral_const_mul,integral_const_mul]
  rfl

theorem upper_law (n : ℕ) (hc : 0 < c) :
    avg n (BP.high 0 c) = H (n+1) c / H n c - c - 1 ∧
    var n (BP.high 0 c) = H (n+2) c / H n c - (H (n+1) c / H n c)^2 - 1 := by
  have hp := H_pos n hc
  have hm : avg n (BP.high 0 c) = H (n+1) c / H n c - c - 1 := by
    rw [avg,upper_lift_one _ hc.le,upper_lift_zero]
    field_simp
    ring
  refine ⟨hm,?_⟩
  rw [var,hm,upper_lift_two _ hc.le,upper_lift_zero]
  field_simp
  ring

theorem r_eq (n : ℕ) (hc : 0 < c) :
    r n c = w (n+1) c / H n c := by
  rw [H_closed n hc.le,w,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

theorem r_pos (n : ℕ) (hc : 0 < c) : 0 < r n c := by
  rw [r_eq n hc,w]
  exact div_pos (by positivity) (H_pos n hc)

theorem high_formula (n : ℕ) (hc : 0 < c) :
    (n:ℝ) - avg n (BP.high 0 c) = c-r n c ∧
    var n (BP.high 0 c) = (n:ℝ) - avg n (BP.high 0 c) * r n c := by
  obtain ⟨hm,hv⟩ := upper_law n hc
  have hp := H_pos n hc
  rw [hm,hv,r_eq n hc,H_succ (n+1) hc.le,H_succ n hc.le,w_exp (n+1),Nat.cast_succ]
  constructor <;> field_simp <;> ring

end Planar.HD
