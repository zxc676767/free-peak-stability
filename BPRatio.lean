import BPMoment

/-! Subtract the multiple of one profile matching the other at the first mean.
The increasing likelihood ratio makes the resulting integrand nonnegative. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

theorem avg_pos (h : Arc s F) (hs : 0 < 1+(n:ℝ)*s) : 0 < avg n F + 1 := by
  rw [avg,sub_add_cancel]
  apply div_pos _ (mass_pos h hs)
  have he (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) : 0 < Real.exp (-y)*(F y)^n*y^1 := by
    rw [pow_one]
    exact mul_pos (mul_pos (Real.exp_pos _) (pow_pos (h.pos y hy) _)) hy
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => (he y hy).le)
    (moment_int h hs (by norm_num : 1 ≤ 2))).mpr ?_
  exact (Measure.measure_Ioi_pos volume (0:ℝ)).trans_le (measure_mono
    (fun y hy => ⟨(he y hy).ne',hy⟩))

def wt (n : ℕ) (F : ℝ → ℝ) (y : ℝ) := Real.exp (-y)*(F y)^n

theorem wt_int (h : Arc s F) (hs : 0 < 1+(n:ℝ)*s) :
    IntegrableOn (wt n F) (Ioi 0) := by
  simpa only [wt,pow_zero,mul_one] using moment_int h hs (le_of_lt
    (show 0 < 2 from by norm_num))

theorem wt_shift_int (h : Arc s F) (hs : 0 < 1+(n:ℝ)*s) (a : ℝ) :
    IntegrableOn (fun t => wt n F t * (t-a)) (Ioi (0:ℝ)) := by
  simp_rw [mul_sub]
  have hi : IntegrableOn (fun t => wt n F t * t) (Ioi (0:ℝ)) := by
    simpa only [wt,pow_one] using moment_int h hs (by norm_num : 1 ≤ 2)
  exact hi.sub ((wt_int h hs).mul_const _)

theorem wt_shift (h : Arc s F) (hs : 0 < 1+(n:ℝ)*s) (a : ℝ) :
    (∫ t in Ioi (0:ℝ), wt n F t * (t-a)) = moment n F 0 * (avg n F + 1 - a) := by
  have he : (∫ t in Ioi (0:ℝ), wt n F t) = moment n F 0 := by simp [moment,wt]
  have he' : (∫ t in Ioi (0:ℝ), wt n F t * t) = moment n F 1 := by simp [moment,wt]
  have hi : IntegrableOn (fun t => wt n F t * t) (Ioi (0:ℝ)) := by
    simpa only [wt,pow_one] using moment_int h hs (by norm_num : 1 ≤ 2)
  simp_rw [mul_sub]
  rw [integral_sub hi ((wt_int h hs).mul_const _),integral_mul_const,he,he',
    avg,sub_add_cancel,mul_div_cancel₀ _ (mass_pos h hs).ne']

def score (n : ℕ) (F G : ℝ → ℝ) (a t : ℝ) :=
  (F a)^n * (wt n G t * (t-a)) - (G a)^n * (wt n F t * (t-a))

theorem score_int (hf : Arc s F) (hg : Arc s G) (hs : 0 < 1+(n:ℝ)*s) (a : ℝ) :
    IntegrableOn (score n F G a) (Ioi 0) :=
  ((wt_shift_int hg hs a).const_mul _).sub ((wt_shift_int hf hs a).const_mul _)

theorem score_eq (hf : Arc s F) (hg : Arc s G) (hs : 0 < 1+(n:ℝ)*s) :
    (∫ t in Ioi (0:ℝ), score n F G (avg n F + 1) t) =
      (F (avg n F + 1))^n * moment n G 0 * (avg n G - avg n F) := by
  unfold score
  rw [integral_sub ((wt_shift_int hg hs _).const_mul _)
    ((wt_shift_int hf hs _).const_mul _),integral_const_mul,integral_const_mul,
    wt_shift hg hs,wt_shift hf hs]
  ring

theorem score_factor (n : ℕ) (F G : ℝ → ℝ) (a t : ℝ) :
    score n F G a t = Real.exp (-t) *
      (((F a * G t)^n - (F t * G a)^n) * (t-a)) := by
  unfold score wt
  rw [mul_pow,mul_pow]
  ring

def Ratio (F G : ℝ → ℝ) := ∀ x y : ℝ, 0 < x → x < y → F y * G x ≤ F x * G y

theorem score_nn (hf : Arc s F) (hg : Arc s G) (hr : Ratio F G)
    (n : ℕ) (ha : 0 < a) (ht : 0 < x) : 0 ≤ score n F G a x := by
  rw [score_factor]
  apply mul_nonneg (Real.exp_pos _).le
  rcases lt_trichotomy x a with h|rfl|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀
      (mul_nonneg (hf.pos _ ha).le (hg.pos _ ht).le) (hr _ _ ht h) _)) (sub_nonpos.mpr h.le)
  · simp
  exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀
    (mul_nonneg (hf.pos _ ht).le (hg.pos _ ha).le) (hr _ _ ha h) _)) (sub_nonneg.mpr h.le)

theorem avg_mono (hf : Arc s F) (hg : Arc s G) (hs : 0 < 1+(n:ℝ)*s)
    (hr : Ratio F G) : avg n F ≤ avg n G := by
  have ha := avg_pos hf hs
  have hu := setIntegral_nonneg (μ:=volume) (f:=score n F G (avg n F+1)) (measurableSet_Ioi (a:=(0:ℝ)))
    (fun _ h => score_nn hf hg hr n ha h)
  rw [score_eq hf hg hs] at hu
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hu
    (mul_pos (pow_pos (hf.pos _ ha) n) (mass_pos hg hs)))


theorem avg_strict (hf : Arc s F) (hg : Arc s G) (hn : 0 < n)
    (hs : 0 < 1+(n:ℝ)*s) (cf : ContinuousOn F (Ioi 0)) (cg : ContinuousOn G (Ioi 0))
    (hr : Ratio F G) (hx : 0 < x) (hy : 0 < y)
    (hl : F y * G x < F x * G y) : avg n F < avg n G := by
  refine (avg_mono hf hg hs hr).lt_of_ne ?_
  intro he
  let a := avg n F + 1
  have ha : 0 < a := avg_pos hf hs
  have hzero : score n F G a =ᵐ[volume.restrict (Ioi 0)] 0 := by
    have hi := score_int hf hg hs a
    apply (integral_eq_zero_iff_of_nonneg_ae _ hi).mp
    · unfold a
      rw [score_eq hf hg hs,he,sub_self,mul_zero]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact score_nn hf hg hr n ha ht
  have hc : ContinuousOn (score n F G a) (Ioi 0) := by
    unfold score wt
    fun_prop
  have hz := Measure.eqOn_open_of_ae_eq hzero isOpen_Ioi hc continuousOn_const
  have heq (t : ℝ) (ht : 0 < t) : F a * G t = F t * G a := by
    by_cases hta : t = a
    · rw [hta]
    have h := hz (show t ∈ Ioi (0:ℝ) from ht)
    rw [score_factor] at h
    apply (pow_left_inj₀ (mul_nonneg (hf.pos _ ha).le (hg.pos _ ht).le)
      (mul_nonneg (hf.pos _ ht).le (hg.pos _ ha).le) hn.ne').mp
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (Real.exp_pos _).ne')).resolve_right (sub_ne_zero.mpr hta))
  apply hl.ne
  apply mul_left_cancel₀ (hf.pos a ha).ne'
  linear_combination F y*(heq x hx) - F x*(heq y hy)

end Planar.BP

