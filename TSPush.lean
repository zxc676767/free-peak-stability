import TSMode

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TS
open BP Dimension ND MT
variable {n : ℕ} {s a m x y z C : ℝ} {f : Space n → ℝ}


open TA
theorem rescale_integral (m : ℝ) {d : ℝ} (hd : 0 < d) (G : ℝ → ℝ) :
    (∫ y, G y) = d * ∫ x, G (m+d*x) := by
  let F := fun x : ℝ => m+d*x
  have he : F '' univ = univ := by
    ext x
    simp only [mem_image,mem_univ,true_and,iff_true]
    exact ⟨(x-m)/d,by unfold F;field_simp⟩
  have hi : InjOn F univ := fun x _ y _ e =>
    mul_left_cancel₀ hd.ne' (add_left_cancel e)
  have h : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt F d univ x := by
    intro x _
    have hh := (((hasDerivAt_id' x).const_mul d).const_add m).hasDerivWithinAt (s:=univ)
    simpa only [mul_one] using hh
  have e := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ h hi G
  simpa only [he,setIntegral_univ,abs_of_pos hd,smul_eq_mul,integral_const_mul] using e

theorem push (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (G : ℝ → ℝ) :
    (∫ t in interval s, G (time s t) * (TF.T (interval s) n (weight s) t * weight s t)) =
    height n s * ∫ x, G (center n s + tau n s*x)*shape n s x := by
  have h : (∫ t in interval s, G (time s t) * (TF.T (interval s) n (weight s) t * weight s t)) =
      ∫ y, G y * (Ioi 0).indicator (P n s) y := by
    simp_rw [← mul_assoc]
    rw [weighted (fun t => G (time s t) * TF.T (interval s) n (weight s) t)]
    simp_rw [time_T,mul_assoc]
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ Ioi (0:ℝ) <;> simp [hy,P]
  rw [h,rescale_integral (center n s) (tau_pos hn hs)]
  simp_rw [scaled_P hn hs,mul_left_comm (G _) (P _ _ _)]
  rw [integral_const_mul,height]
  ring

def shift (n : ℕ) (s : ℝ) :=
  (TF.referenceMean (interval s) n (weight s) (time s)-center n s)/tau n s

theorem total (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    height n s * (∫ x, shape n s x) = 1 := by
  simpa only [one_mul] using (push hn hs (fun _ => 1)).symm.trans
    (by simpa only [one_mul] using (model hn hs).T_mass)

theorem first (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    shift n s = height n s * ∫ x, x*shape n s x := by
  have h := model hn hs
  have hp := tau_pos hn hs
  unfold shift TF.referenceMean
  have he : (∫ t in interval s, time s t * TF.T (interval s) n (weight s) t * weight s t) -
        center n s =
      ∫ t in interval s, (time s t-center n s)*(TF.T (interval s) n (weight s) t * weight s t) := by
    simp_rw [sub_mul,← mul_assoc]
    rw [integral_sub h.lT_int (by simpa only [← mul_assoc] using h.T_int.integrable.const_mul (center n s))]
    simp_rw [mul_assoc (center n s)]
    rw [integral_const_mul,show (∫ t in interval s,
      TF.T (interval s) n (weight s) t * weight s t) = 1 from h.T_mass,mul_one]
  rw [he,push hn hs (fun y => y-center n s)]
  simp_rw [add_sub_cancel_left,mul_assoc (tau n s)]
  rw [integral_const_mul,div_eq_iff hp.ne']
  ring

end Planar.TS
