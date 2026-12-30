import Z8FGeometry
import Z8FScalar
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8F
open ND Dimension CX Z7
set_option maxHeartbeats 900000
variable {n : ℕ} {f : Space n → ℝ} {a b c u v t x y z w r : ℝ} {g : ℝ → ℝ}


def sd (f : Space n → ℝ) := Real.sqrt (BL.variance f + 1)

def coeff (f : Space n → ℝ) (t : ℝ) := rho f t * sd f

def center (f : Space n → ℝ) (t : ℝ) := (t-(BL.mean f+1))/sd f

theorem sd_pos (f : Space n → ℝ) : 0 < sd f :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (integral_nonneg fun _ => sq_nonneg _) one_pos)

theorem coeff_sq (f : Space n → ℝ) (t : ℝ) :
    coeff f t ^2 = rho f t ^2 * (BL.variance f + 1) := by
  have hv : 0 ≤ BL.variance f := integral_nonneg fun _ => sq_nonneg _
  rw [coeff,mul_pow,sd,Real.sq_sqrt (add_nonneg hv zero_le_one)]

theorem coeff_center (f : Space n → ℝ) (t : ℝ) :
    coeff f t * center f t = rho f t * (t-(BL.mean f+1)) := by
  rw [coeff,center,mul_assoc,mul_div_cancel₀ _ (sd_pos f).ne']

theorem forward (hn : 0 < n) (hf : Law 0 f) (ht : 0 < t) :
    Scalar (left f t) (right f t) (coeff f t) (center f t) := by
  letI := prob hf
  have hp := left_pos hn hf ht
  have hq := right_pos hn hf ht
  have he := sides_sum hf t
  have hr := rho_pos hn hf ht
  have h := Z8G.both (U:=fun x => x) (t:=t) (first_int hn hf) (square_int hn hf)
    hp hq he hr (left_exp hn hf ht) (right_exp hn hf ht) (left_lower hn hf ht)
    (left_submult hn hf t) (right_submult hn hf t)
    (by rw [lower_set,sub_zero]) (by rw [upper_set,add_zero])
  dsimp only at h
  rw [variance hn hf,mean hn hf] at h
  refine ⟨hp,hq,he,mul_pos hr (sd_pos f),rho f t * Z8G.mass (law f) (fun x => t-x),
    rho f t * Z8G.mass (law f) (fun x => x-t),?_⟩
  rwa [coeff_sq,coeff_center]

theorem reflected (hn : 0 < n) (hf : Law 0 f) (ht : 0 < t) :
    Scalar (right f t) (left f t) (coeff f t) (-center f t) := by
  letI := prob hf
  have hp := left_pos hn hf ht
  have hq := right_pos hn hf ht
  have he := (add_comm _ _).trans (sides_sum hf t)
  have hr := rho_pos hn hf ht
  have hj : Integrable (fun x => (-x)^2) (law f) := by
    simpa only [neg_sq] using square_int hn hf
  have h := Z8G.both (U:=fun x => -x) (t:= -t) (first_int hn hf).neg hj
    hq hp he hr (by simpa only [neg_sub_neg] using right_exp hn hf ht)
    (by simpa only [neg_sub_neg] using left_exp hn hf ht)
    (by simpa only [neg_sub_neg] using right_lower hn hf ht)
    (by simpa only [neg_sub_neg] using right_submult hn hf t)
    (by simpa only [neg_sub_neg] using left_submult hn hf t)
    (by simp only [neg_sub_neg,upper_set,add_zero])
    (by simp only [neg_sub_neg,lower_set,sub_zero])
  have hm : (∫ x,-x ∂law f) = -(∫ x,x ∂law f) := integral_neg (fun x => x)
  have hv : (∫ x,(-x - ∫ w,-w ∂law f)^2 ∂law f) = BL.variance f + 1 := by
    rw [hm,← variance hn hf]
    apply integral_congr_ae
    filter_upwards with x
    ring
  dsimp only at h
  rw [hv,hm,mean hn hf] at h
  simp only [neg_sub_neg] at h
  refine ⟨hq,hp,he,mul_pos hr (sd_pos f),rho f t * Z8G.mass (law f) (fun x => x-t),
    rho f t * Z8G.mass (law f) (fun x => t-x),?_⟩
  rwa [coeff_sq,mul_neg,coeff_center,← mul_neg,neg_sub]

end Planar.Z8F