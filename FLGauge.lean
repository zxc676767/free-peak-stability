import FLIntegral

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FL
open BP Ref ND Dimension V V.Free
variable {n : ℕ} {s c d R a b t : ℝ} {f g h : Space n → ℝ}

theorem tv_symm (f g : Space n → ℝ) : BL.tv f g = BL.tv g f := by
  unfold BL.tv
  simp_rw [abs_sub_comm (f _) (g _)]

theorem triangle (hf : Law s f) (hg : Law s g) (hh : Law s h) :
    BL.tv f h ≤ BL.tv f g + BL.tv g h := by
  have hi : Integrable (fun x => |f x-g x|) := (hf.integrable.sub hg.integrable).abs
  have hj : Integrable (fun x => |g x-h x|) := (hg.integrable.sub hh.integrable).abs
  rw [BL.tv,BL.tv,BL.tv,← add_div,← integral_add hi hj]
  exact div_le_div_of_nonneg_right (integral_mono (hf.integrable.sub hh.integrable).abs
    (hi.add hj) (fun x => abs_sub_le _ _ _)) (by norm_num)

theorem support (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (he : BL.mean f = Center.mu n s) (hd : 0 < d) (ht : 0 ≤ t) :
    Flat.small n s 0 d + (1-t/(M f * Real.exp (-d))) * ref n s d ≤ pressure f t := by
  rw [← pressure_eq hf hn hs he hd,← level_mass hf hn hs he hd,← mul_assoc,sub_mul,
    one_mul,div_mul_cancel₀ _ (mul_pos hf.M_eq.1 (Real.exp_pos _)).ne']
  exact pressure_support hf ht d

theorem gauge_tv (hf : Law s f) (hg : Law s g) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (he : BL.mean f = Center.mu n s) (he' : BL.mean g = Center.mu n s) (hd : 0 < d) :
    (1-M g/M f) * ref n s d ≤ BL.tv f g := by
  have ht := (mul_pos hg.M_eq.1 (Real.exp_pos (-d))).le
  have hl := support hf hn hs he hd ht
  rw [mul_div_mul_right _ _ (Real.exp_pos _).ne'] at hl
  have hu := pressure_tv hf hg ht
  rw [pressure_eq hg hn hs he' hd] at hu
  linarith only [hl,hu]

theorem peak_guard (hf : Law s f) (hg : Law s g) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (he : BL.mean f = Center.mu n s) (he' : BL.mean g = Center.mu n s) (hd : 0 < d) :
    |M f - M g| * ref n s d ≤ max (M f) (M g) * BL.tv f g := by
  have h₀ := hf.M_eq.1
  have h₁ := hg.M_eq.1
  rcases le_total (M g) (M f) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left h]
    have hz := mul_le_mul_of_nonneg_left (gauge_tv hf hg hn hs he he' hd) h₀.le
    rwa [← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ h₀.ne'] at hz
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),max_eq_right h,tv_symm]
  have hz := mul_le_mul_of_nonneg_left (gauge_tv hg hf hn hs he' he hd) h₁.le
  rwa [← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ h₁.ne'] at hz

end Planar.FL

