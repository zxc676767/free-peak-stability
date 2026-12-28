import MTWeight
import BPProfile
import TPProjection

/-! Change from the weighted power-profile model to the law of
information and the exact projection formula. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.TL
open Ref CX BP ND Dimension
variable {n : ℕ} {s a b t y m : ℝ} {f : Space n → ℝ}

theorem J_eq (n : ℕ) (s : ℝ) :
    TF.J (BP.interval s) n (MT.weight s) = BP.moment n (Ref.T s) 0 := by
  rw [TF.J,TF.mass,MT.weighted,moment]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [pow_zero,mul_one,mul_comm]

theorem T_eq (hs : 0 < 1+(n:ℝ)*s) (x : ℝ) :
    TF.T (BP.interval s) n (MT.weight s) x = normC n s * x^n := by
  rw [TF.T,J_eq]
  apply (div_eq_iff (mass_pos (T_arc s) hs).ne').mpr
  rw [mul_right_comm,ref_mass hs,one_mul]

theorem mass_eq (h : Law s f) (hn : 0 < n) :
    TF.mass (BP.interval s) (MT.weight s) (fun t => BP.radius s f t ^ n) = 1 := by
  rw [TF.mass,MT.weighted,← (pR_mass h hn).2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  rw [pR,mul_comm]

theorem D_eq (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    TF.D (BP.interval s) n (MT.weight s) (fun t => BP.radius s f t ^ n) = TD.dist s f := by
  rw [TF.D,MT.weighted (fun t => |TF.T (BP.interval s) n (MT.weight s) t -
      BP.radius s f t ^ n|),TD.projection h hn hs,one_div,← div_eq_inv_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [T_eq hs,← pR_eq h hn,reference_density hs ht,pR,← mul_sub,abs_mul,
    abs_of_pos (Real.exp_pos _),abs_sub_comm,mul_comm]

theorem d_eq (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    TF.d (BP.interval s) n (MT.weight s) (BP.time s)
      (fun t => BP.radius s f t ^ n) = Center.mu n s - BL.mean f := by
  letI := h.sampling_prob
  let F := p (sampling f) (information f)
  let G := p (Center.cube n) (Center.W n s)
  have hi := p_mom (info_meas h) (h.moments hn hs).1
  have hj := p_mom (Center.W_measurable n s) (Ref.W_integrable hs)
  rw [TF.d,MT.weighted (fun t => BP.time s t*(TF.T (BP.interval s) n (MT.weight s) t -
      BP.radius s f t ^ n))]
  trans ∫ y, (G y*y-F y*y)
  · rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [ae_ne_real 0] with y hy
    unfold F G
    rcases lt_or_gt_of_ne hy with h'|h'
    · rw [indicator_of_not_mem (show y ∉ Ioi (0:ℝ) from not_lt.mpr h'.le),
        p_zero (info_nn h) h',p_zero (Ref.W_nonneg hs) h']
      ring
    rw [indicator_of_mem (show y ∈ Ioi (0:ℝ) from h'),time_T,T_eq hs,← pR_eq h hn,
      reference_density hs h',pR]
    ring
  unfold F G
  rw [integral_sub hj hi,p_mean (info_meas h) (h.moments hn hs).1,
    p_mean (Center.W_measurable n s) (Ref.W_integrable hs),Ref.W_mean hs,BL.mean]
  ring

theorem D_congr {w X Y : ℝ → ℝ} (he : EqOn X Y (BP.interval s)) :
    TF.D (BP.interval s) n w X = TF.D (BP.interval s) n w Y := by
  rw [TF.D,TF.D]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (BP.interval_meas s)] with t ht
  rw [he ht]

theorem d_congr {w l X Y : ℝ → ℝ} (he : EqOn X Y (BP.interval s)) :
    TF.d (BP.interval s) n w l X = TF.d (BP.interval s) n w l Y := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (BP.interval_meas s)] with t ht
  rw [he ht]

end Planar.TL
