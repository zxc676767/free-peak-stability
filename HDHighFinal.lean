import HDUpper
import HDSquare

/-! The upper law and a direct second-moment bound on the removed
part of the complete gamma integral. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar.HD
open BP
variable {c : ℝ} {n : ℕ}

theorem high_first (n : ℕ) (hc : 0 < c) :
    H (n+1) c / H n c = (n:ℝ)+1 + r n c := by
  have hp := H_pos n hc
  rw [H_succ _ hc.le,r_eq n hc]
  field_simp

theorem high_second (n : ℕ) (hc : 0 < c) :
    H (n+2) c / H n c = ((n:ℝ)+2) * (H (n+1) c / H n c) + c * r n c := by
  rw [H_succ (n+1) hc.le,w_exp (n+1),r_eq n hc,Nat.cast_succ,
    show (n:ℝ)+1+1 = n+2 by ring,add_div,← mul_div_assoc,← mul_div_assoc]

theorem high_nonneg_lift (n : ℕ) (hc : 0 < c) : 0 ≤ var n (BP.high 0 c) + 1 := by
  rw [(upper_law n hc).2,sub_add_cancel]
  exact w_variance (fun k => w_int_H k hc.le) measurableSet_Ioi
    (Ioi_subset_Ioi hc.le) (H_pos n hc)

theorem gamma_chebyshev (n : ℕ) (hle : c < (n:ℝ)+1) :
    G n c / (n.factorial:ℝ) ≤ ((n:ℝ)+1) / ((n:ℝ)+1-c)^2 := by
  have hd := sub_pos.mpr hle
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm, G,
    ← integral_const_mul,← centered_total]
  have hi := (centered_exact w_int n ((n:ℝ)+1)).1
  have ht : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun x => w n x * (x-((n:ℝ)+1))^2) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg
        (show 0 < x from hx).le n)) (sq_nonneg _)
  refine le_trans ?_ (setIntegral_mono_set (s:=Ioc (0:ℝ) c) hi ht (Eventually.of_forall fun x hx => hx.1))
  apply setIntegral_mono_on ((w_int_G n c).const_mul _) (hi.mono_set Ioc_subset_Ioi_self)
    measurableSet_Ioc
  intro x hx
  rw [mul_comm _ (w n x),show (x-((n:ℝ)+1))^2 = ((n:ℝ)+1-x)^2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (sub_le_sub_left hx.2 _) 2)
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.1.le _))

end Planar.HD
