import Lift
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Cubic

/-! # Theorem 8.1. The radial reduction and the change of variables in every section.

We integrate the power on the strict positive set, including for p = 0.
The product space has three Euclidean coordinates and n − 3 real coordinates.
The volume used below is the corresponding product Lebesgue measure. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Geometry

variable {p : ℝ}

/-- Extension by zero of a power defined on the positive half-line. -/
def power (p t : ℝ) : ℝ := if 0 < t then t^p else 0

lemma power_nonneg (p t : ℝ) : 0 ≤ power p t := by
  unfold power
  split
  · exact Real.rpow_nonneg (by positivity) _
  · exact le_rfl

lemma power_measurable (p : ℝ) : Measurable (power p) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_id.pow_const _) measurable_const

/-- Unit section at radial coordinate t. -/
def profile (t : ℝ) := max (min 1 (3/2 - t)) 0

private lemma radial_raw (hp : -1 < p) :
    3 * (∫ y in Ioi (0:ℝ), y^2 * power p (profile y)) = Cubic.radial p := by
  let f := fun y : ℝ => y^2 * (min 1 (3/2 - y))^p
  let g := fun t : ℝ => (1-t)^p * (t+1/2)^2
  have support : (fun y : ℝ => y^2 * power p (profile y)) =
      (Iio (3/2:ℝ)).indicator f := by
    ext y
    by_cases hy : y < 3/2
    · have h : 0 < min 1 (3/2-y) := lt_min one_pos (sub_pos.mpr hy)
      rw [indicator_of_mem (mem_Iio.mpr hy)]
      simp only [profile, power, max_eq_left h.le, if_pos h, f]
    · have h : min 1 (3/2-y) ≤ 0 := (min_le_right _ _).trans (by linarith)
      rw [indicator_of_not_mem (show y ∉ Iio (3/2:ℝ) from hy)]
      simp [profile, max_eq_right h, power]
  have left (y : ℝ) (h : y ≤ 1/2) : f y = y^2 := by
    simp [f, min_eq_left (show 1 ≤ 3/2-y by linarith)]
  have right (y : ℝ) (h : 1/2 ≤ y) : f y = g (y - 1/2) := by
    simp only [f, g, min_eq_right (show 3/2-y ≤ 1 by linarith), sub_add_cancel,
      show 1-(y-1/2) = 3/2-y by ring, mul_comm]
  have il : IntervalIntegrable f volume 0 (1/2) := by
    have hh : IntervalIntegrable (fun y : ℝ => y^2) volume 0 (1/2) :=
      (continuous_id.pow 2).intervalIntegrable _ _
    apply hh.congr
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact (left y hy.2).symm
  have ir : IntervalIntegrable f volume (1/2) (3/2) := by
    have hh := (Cubic.radial_integrable hp).comp_sub_right (1/2)
    rw [zero_add, show (1:ℝ)+1/2 = 3/2 by norm_num] at hh
    apply hh.congr
    rw [uIoc_of_le (by norm_num : (1:ℝ)/2 ≤ 3/2)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact (right y hy.1.le).symm
  have vl : (∫ y in (0:ℝ)..1/2, f y) = (1/2:ℝ)^3/3 := by
    calc
      _ = ∫ y in (0:ℝ)..1/2, y^2 := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
        exact fun y hy => left y hy.2
      _ = _ := by rw [integral_pow]; norm_num
  have vr : (∫ y in (1/2:ℝ)..3/2, f y) = ∫ t in (0:ℝ)..1, g t := by
    calc
      _ = ∫ y in (1/2:ℝ)..3/2, g (y-1/2) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num : (1:ℝ)/2 ≤ 3/2)]
        exact fun y hy => right y hy.1
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_right g, sub_self,
          show (3/2:ℝ)-1/2 = 1 by norm_num]
  rw [support, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
      (by norm_num : (0:ℝ) ≤ 3/2), ← intervalIntegral.integral_add_adjacent_intervals il ir, vl, vr]
  unfold g Cubic.radial
  ring

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev X (n : ℕ) := E × (Fin (n - 3) → ℝ)

def V := volume.real (Metric.ball (0 : E) 1)

theorem V_pos : 0 < V :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
    measure_ball_lt_top.ne

/-- Polar coordinates for the 3-dimensional flat-top section. -/
theorem radial (hp : -1 < p) :
    (∫ x : E, power p (profile ‖x‖)) = V * Cubic.radial p := by
  rw [integral_fun_norm_addHaar (volume : Measure E) (fun y => power p (profile y))]
  have hd : Module.finrank ℝ E = 3 := by simp [E]
  rw [hd, show 3 - 1 = (2:ℕ) by norm_num, nsmul_eq_mul, smul_eq_mul]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  rw [← radial_raw hp, V]
  ring

variable {n : ℕ}

/-- The exact function gₙ from Theorem 8.1. -/
def shape (n : ℕ) (y : X n) : ℝ :=
  max (min (Lift.b y.2) (3/2 * Lift.b y.2 - ‖y.1‖)) 0

theorem continuous_shape (n : ℕ) : Continuous (shape n) := by
  unfold shape Lift.b
  fun_prop

theorem shape_nonneg (n : ℕ) (y : X n) : 0 ≤ shape n y :=
  le_max_right _ _

theorem shape_scale {z : Fin (n-3) → ℝ} (hz : 0 < Lift.b z) (x : E) :
    shape n (x,z) = Lift.b z * profile ‖(Lift.b z)⁻¹ • x‖ := by
  have he : Lift.b z * (3/2 - (Lift.b z)⁻¹ * ‖x‖) = 3/2 * Lift.b z - ‖x‖ := by
    field_simp
    ring
  simp only [shape, profile, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hz), mul_max_of_nonneg _ _ hz.le, mul_zero,
    mul_min_of_nonneg _ _ hz.le, mul_one, he]

theorem shape_zero {z : Fin (n-3) → ℝ} (hz : Lift.b z ≤ 0) (x : E) :
    shape n (x,z) = 0 :=
  max_eq_right ((min_le_left _ _).trans hz)

private lemma power_mul {u t : ℝ} (hu : 0 < u) (p : ℝ) :
    power p (u*t) = u^p * power p t := by
  unfold power
  by_cases ht : 0 < t
  · rw [if_pos ht, if_pos (mul_pos hu ht), Real.mul_rpow hu.le ht.le]
  · rw [if_neg ht, if_neg (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hu.le
      (not_lt.mp ht))), mul_zero]

/-- The factor b³ is the Jacobian of the 3-dimensional dilation. -/
theorem section_integral (n : ℕ) (hp : -1 < p) (z : Fin (n-3) → ℝ) :
    (∫ x : E, power p (shape n (x,z))) =
      V * Cubic.radial p * power (p+3) (Lift.b z) := by
  by_cases hz : 0 < Lift.b z
  · have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E)
      (fun x => power p (profile ‖x‖)) hz.le
    simp_rw [shape_scale (n := n) hz, power_mul hz]
    rw [integral_const_mul, h, radial hp, smul_eq_mul, power, if_pos hz,
      Real.rpow_add hz, show Module.finrank ℝ E = 3 by simp [E],
      show Lift.b z ^ (3:ℝ) = Lift.b z ^ (3:ℕ) by
        simpa using Real.rpow_natCast (Lift.b z) 3]
    ring
  · simp [shape_zero (n := n) (le_of_not_gt hz), power, hz]

private lemma section_integrable (n : ℕ) (hp : -1 < p) (z : Fin (n-3) → ℝ) :
    Integrable (fun x : E => power p (shape n (x,z))) := by
  by_cases hz : 0 < Lift.b z
  · by_contra h
    have hpos : 0 < V * Cubic.radial p * power (p+3) (Lift.b z) := by
      rw [power, if_pos hz]
      exact mul_pos (mul_pos V_pos (Cubic.radial_pos hp)) (Real.rpow_pos_of_pos hz _)
    rw [← section_integral n hp z, integral_undef h] at hpos
    exact (lt_irrefl _ hpos)
  · simp [shape_zero (n := n) (le_of_not_gt hz), power]

private lemma b_power_integrable (k : ℕ) (hp : -1 < p) :
    Integrable (fun z : Fin k → ℝ => power (p+3) (Lift.b z)) := by
  have hm : Measurable (@Lift.b k) := by unfold Lift.b; fun_prop
  exact (integrable_indicator_iff (measurableSet_lt measurable_const hm)).mpr
    (Lift.b_integrable hp k)

/-- Fubini applies for every p > −1, including when the integrand blows up
at the boundary. -/
theorem integrable_power_shape (n : ℕ) (hp : -1 < p) :
    Integrable (fun y : X n => power p (shape n y)) := by
  have hm := (power_measurable p).comp (continuous_shape n).measurable
  rw [Measure.volume_eq_prod]
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (section_integrable n hp), ?_⟩
  apply ((b_power_integrable (n-3) hp).const_mul (V*Cubic.radial p)).congr
  filter_upwards with z
  rw [← section_integral n hp z]
  apply integral_congr_ae
  filter_upwards with x
  exact (Real.norm_of_nonneg (power_nonneg _ _)).symm

def I (n : ℕ) (p : ℝ) :=
   ∫ y in {y : X n | 0 < shape n y}, (shape n y)^p

theorem shape_integrableOn (n : ℕ) (hp : -1 < p) :
    IntegrableOn (fun y => shape n y ^ p) {y | 0 < shape n y} :=
  (integrable_indicator_iff
    (measurableSet_lt measurable_const (continuous_shape n).measurable)).mp
    (integrable_power_shape n hp)

/-- The geometric integral over the actual positive set agrees with the
two reduced integrals. -/
theorem I_eq (n : ℕ) (hp : -1 < p) : I n p = Lift.moment n V p := by
  have hfi := integrable_power_shape n hp
  rw [Measure.volume_eq_prod] at hfi
  have hm : Measurable (@Lift.b (n-3)) := by unfold Lift.b; fun_prop
  rw [I, ← integral_indicator (measurableSet_lt measurable_const
    (continuous_shape n).measurable)]
  change (∫ y : X n, power p (shape n y)) = _
  rw [Measure.volume_eq_prod, integral_prod_symm _ hfi]
  simp_rw [section_integral n hp]
  rw [integral_const_mul, Lift.moment,
    ← integral_indicator (measurableSet_lt measurable_const hm)]
  rfl

theorem I_pos (hn : 3 ≤ n) (hp : -1 < p) : 0 < I n p := by
  rw [I_eq n hp]
  exact Lift.moment_pos hn V_pos hp

/-! Geometry of the positive set. -/

theorem shape_origin (n : ℕ) : shape n 0 = 1 := by
  norm_num [shape, Lift.b]

theorem shape_le_one (n : ℕ) (y : X n) : shape n y ≤ 1 := by
  have hb : Lift.b y.2 ≤ 1 := by unfold Lift.b; exact sub_le_self _ (by positivity)
  exact max_le ((min_le_left _ _).trans hb) zero_le_one

theorem shape_neg (n : ℕ) (y : X n) : shape n (-y) = shape n y := by
  simp [shape, Lift.b]

theorem shape_pos_iff (n : ℕ) (y : X n) :
    0 < shape n y ↔ 2*(∑ i, |y.2 i|) + 2*‖y.1‖/3 < 1 := by
  simp only [shape, lt_max_iff, lt_self_iff_false, or_false, lt_min_iff, Lift.b]
  constructor
  · intro h
    linarith [h.2]
  · intro h
    constructor <;> linarith [norm_nonneg y.1]

theorem shape_compact (n : ℕ) : HasCompactSupport (shape n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X n) 2)
  intro y hy
  have hp : 0 < shape n y := lt_of_le_of_ne (shape_nonneg n y) (Ne.symm hy)
  rw [shape_pos_iff] at hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  apply max_le
  · have h : 0 ≤ ∑ i, |y.2 i| := by positivity
    linarith
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
    intro i
    rw [Real.norm_eq_abs]
    have hh : |y.2 i| ≤ ∑ j, |y.2 j| :=
      Finset.single_le_sum (f := fun j => |y.2 j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [norm_nonneg y.1]

private lemma b_concave {k : ℕ} (x y : Fin k → ℝ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v = 1) :
    u * Lift.b x + v * Lift.b y ≤ Lift.b (u • x + v • y) := by
  have hh : (∑ i, |(u • x + v • y) i|) ≤ u * (∑ i, |x i|) + v * (∑ i, |y i|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] using
      abs_add_le (u*x i) (v*y i)
  unfold Lift.b
  linarith only [hh, h]

private lemma shape_jensen {x y : X n} (hx : 0 < shape n x) (hy : 0 < shape n y)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v = 1) :
    u * shape n x + v * shape n y ≤ shape n (u • x + v • y) := by
  have h_b := b_concave x.2 y.2 hu hv h
  have h_norm : ‖u • x.1 + v • y.1‖ ≤ u * ‖x.1‖ + v * ‖y.1‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu, abs_of_nonneg hv] using
      norm_add_le (u • x.1) (v • y.1)
  have hxy (z : X n) (hz : 0 < shape n z) :
      shape n z ≤ Lift.b z.2 ∧ shape n z ≤ 3/2 * Lift.b z.2 - ‖z.1‖ := by
    unfold shape at hz ⊢
    rw [max_eq_left ((lt_max_iff.mp hz).resolve_right (lt_irrefl _)).le]
    exact ⟨min_le_left _ _, min_le_right _ _⟩
  refine le_trans (le_min ?_ ?_) (le_max_left _ _)
  · exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (hxy x hx).1 hu)
      (mul_le_mul_of_nonneg_left (hxy y hy).1 hv)) h_b
  · change _ ≤ 3/2 * Lift.b (u • x.2 + v • y.2) - ‖u • x.1 + v • y.1‖
    linarith only [h_b, h_norm, mul_le_mul_of_nonneg_left (hxy x hx).2 hu,
      mul_le_mul_of_nonneg_left (hxy y hy).2 hv]

theorem shape_concave (n : ℕ) :
    ConcaveOn ℝ {y : X n | 0 < shape n y} (shape n) := by
  constructor
  · intro x hx y hy u v hu hv h
    change 0 < shape n x at hx
    change 0 < shape n y at hy
    apply lt_of_lt_of_le _ (shape_jensen hx hy hu hv h)
    rcases lt_or_eq_of_le hu with hu' | hu'
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' hx) (mul_nonneg hv hy.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hu hx.le) (mul_pos (by linarith) hy)
  · intro x hx y hy u v hu hv h
    exact shape_jensen hx hy hu hv h

end Planar.Geometry
