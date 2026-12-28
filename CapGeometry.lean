import CapRadial

/-! Reduction of the power integral on the strict positive set, in
every nonzero Euclidean dimension, to the radial shell and the plateau. -/

noncomputable section
open MeasureTheory Set Filter
open Planar.Geometry (power)
namespace Planar.Cap

variable {n : ℕ} {c p : ℝ}

abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)
def V (n : ℕ) := volume.real (Metric.ball (0 : X n) 1)

theorem V_pos (n : ℕ) : 0 < V n :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : X n) zero_lt_one).ne'
    measure_ball_lt_top.ne

def profile (c t : ℝ) := max (min 1 (1+c-t)) 0
def shape (n : ℕ) (c : ℝ) (x : X n) := profile c ‖x‖
def I (n : ℕ) (c p : ℝ) := ∫ x in {x : X n | 0 < shape n c x}, (shape n c x)^p

theorem continuous_shape (n : ℕ) (c : ℝ) : Continuous (shape n c) := by
  unfold shape profile
  fun_prop

theorem shape_nonneg (n : ℕ) (c : ℝ) (x : X n) : 0 ≤ shape n c x := le_max_right _ _

theorem shape_neg (n : ℕ) (c : ℝ) (x : X n) : shape n c (-x) = shape n c x := by
  rw [shape,shape,norm_neg]

theorem shape_pos_iff (n : ℕ) (c : ℝ) (x : X n) :
    0 < shape n c x ↔ ‖x‖ < 1+c := by
  simp only [shape,profile,lt_max_iff,lt_self_iff_false,or_false,lt_min_iff,
    zero_lt_one,true_and,sub_pos]

theorem shape_compact (n : ℕ) (c : ℝ) : HasCompactSupport (shape n c) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X n) (1+c))
  intro y hy
  have hp : 0 < shape n c y := lt_of_le_of_ne (shape_nonneg n c y) (Ne.symm hy)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ((shape_pos_iff n c y).mp hp).le

theorem shape_concave (n : ℕ) (c : ℝ) :
    ConcaveOn ℝ {y : X n | 0 < shape n c y} (shape n c) := by
  have he : {y : X n | 0 < shape n c y} = Metric.ball (0:X n) (1+c) := by
    ext y
    simp only [mem_setOf_eq,shape_pos_iff,Metric.mem_ball,dist_zero_right]
  constructor
  · rw [he]
    exact convex_ball _ _
  · intro x hx y hy a b ha hb hab
    have ub (v : X n) (hv : 0 < shape n c v) :
        shape n c v ≤ 1 ∧ shape n c v ≤ 1+c-‖v‖ := by
      unfold shape profile at hv ⊢
      rw [max_eq_left ((lt_max_iff.mp hv).resolve_right (lt_irrefl _)).le]
      exact ⟨min_le_left _ _, min_le_right _ _⟩
    have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] using
        norm_add_le (a • x) (b • y)
    refine le_trans (le_min ?_ ?_) (le_max_left _ _)
    · simp only [smul_eq_mul]
      linarith only [hab,mul_le_mul_of_nonneg_left (ub x hx).1 ha,
        mul_le_mul_of_nonneg_left (ub y hy).1 hb]
    · simp only [smul_eq_mul]
      linarith only [congrArg (fun t => (1+c)*t) hab,hnorm,
        mul_le_mul_of_nonneg_left (ub x hx).2 ha,mul_le_mul_of_nonneg_left (ub y hy).2 hb]

theorem radial_raw (n : ℕ) (hc : 0 < c) (hp : -1 < p) :
    (n+1:ℝ) * (∫ y in Ioi (0:ℝ), y^n * power p (profile c y)) = radial (n+1) c p := by
  let f := fun y : ℝ => y^n * (min 1 (1+c-y))^p
  let g := fun t : ℝ => t^p * (1+c-t)^n
  have support : (fun y : ℝ => y^n * power p (profile c y)) =
      (Iio (1+c)).indicator f := by
    ext y
    by_cases hy : y < 1+c
    · have h : 0 < min 1 (1+c-y) := lt_min one_pos (sub_pos.mpr hy)
      rw [indicator_of_mem (mem_Iio.mpr hy)]
      simp only [profile, power, max_eq_left h.le, if_pos h, f]
    · have h : min 1 (1+c-y) ≤ 0 := (min_le_right _ _).trans (by linarith)
      rw [indicator_of_not_mem (show y ∉ Iio (1+c) from hy)]
      simp [profile, max_eq_right h, power]
  have left (y : ℝ) (h : y ≤ c) : f y = y^n := by
    simp [f, min_eq_left (show 1 ≤ 1+c-y by linarith)]
  have right (y : ℝ) (h : c ≤ y) : f y = g (1+c-y) := by
    simp only [f, g, min_eq_right (show 1+c-y ≤ 1 by linarith),sub_sub_cancel,mul_comm]
  have il : IntervalIntegrable f volume 0 c := by
    have hh : IntervalIntegrable (fun y : ℝ => y^n) volume 0 c :=
      (continuous_id.pow n).intervalIntegrable _ _
    apply hh.congr
    rw [uIoc_of_le hc.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact (left y hy.2).symm
  have hle : c ≤ 1+c := by linarith
  have ir : IntervalIntegrable f volume c (1+c) := by
    have hh := ((shell_integrable n c hp).comp_sub_left (1+c)).symm
    rw [sub_zero, show 1+c-1 = c by ring] at hh
    apply hh.congr
    rw [uIoc_of_le hle]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact (right y hy.1.le).symm
  have vl : (∫ y in (0:ℝ)..c, f y) = c^(n+1)/(n+1:ℝ) := by
    calc
      _ = ∫ y in (0:ℝ)..c, y^n := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hc.le]
        exact fun y hy => left y hy.2
      _ = _ := by rw [integral_pow]; simp
  have vr : (∫ y in c..(1+c), f y) = ∫ t in (0:ℝ)..1, g t := by
    calc
      _ = ∫ y in c..(1+c), g (1+c-y) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hle]
        exact fun y hy => right y hy.1
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left g, sub_self,add_sub_cancel_right]
  rw [support, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : 0 ≤ 1+c),
    ← intervalIntegral.integral_add_adjacent_intervals il ir, vl, vr,radial,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_add,mul_div_cancel₀ _ (by positivity)]
  rfl

theorem I_eq (hn : 1 ≤ n) (hc : 0 < c) (hp : -1 < p) :
    I n c p = V n * radial n c p := by
  cases n with
  | zero => omega
  | succ n =>
    rw [I, ← integral_indicator (measurableSet_lt measurable_const
      (continuous_shape (n+1) c).measurable)]
    change (∫ y : X (n+1), power p (profile c ‖y‖)) = _
    rw [integral_fun_norm_addHaar (volume : Measure (X (n+1))) (fun y => power p (profile c y))]
    have hd : Module.finrank ℝ (X (n+1)) = n+1 := by simp [X]
    rw [hd,Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul]
    simp only [smul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [← radial_raw n hc hp,V]
    ring

theorem I_pos (hn : 1 ≤ n) (hc : 0 < c) (hp : -1 < p) : 0 < I n c p := by
  rw [I_eq hn hc hp]
  exact mul_pos (V_pos n) (radial_pos n hc hp)

theorem shape_integrableOn (hn : 1 ≤ n) (hc : 0 < c) (hp : -1 < p) :
    IntegrableOn (fun y => shape n c y ^ p) {y | 0 < shape n c y} := by
  by_contra h
  have hh := I_pos hn hc hp
  rw [I,integral_undef h] at hh
  exact (lt_irrefl _ hh)

theorem integrable_power_shape (hn : 1 ≤ n) (hc : 0 < c) (hp : -1 < p) :
    Integrable (fun y : X n => power p (shape n c y)) :=
  (integrable_indicator_iff
    (measurableSet_lt measurable_const (continuous_shape n c).measurable)).mpr
    (shape_integrableOn hn hc hp)

end Planar.Cap
