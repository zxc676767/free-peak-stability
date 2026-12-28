import Core
import Mathlib.MeasureTheory.Integral.Pi

/-! Independent exponentials realized explicitly as negative logarithms
of the coordinates of the uniform product probability on the unit cube. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar.Center

local instance unit_prob : IsProbabilityMeasure unitM := by
  constructor
  simp [unitM,Real.volume_Ioo]

def cube (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => unitM)
instance cube_prob (n : ℕ) : IsProbabilityMeasure (cube n) := by
  unfold cube
  infer_instance

def rate {n : ℕ} (s : ℝ) (i : Fin n) := 1 + ((i:ℕ)+1:ℝ)*s
def W (n : ℕ) (s : ℝ) (x : Fin n → ℝ) := ∑ i : Fin n, -Real.log (x i) / rate s i
def mu (n : ℕ) (s : ℝ) := ∑ j ∈ Finset.Icc 1 n, 1 / (1 + (j:ℝ)*s)

variable {n : ℕ} {s : ℝ}

theorem rate_lower (hs : 0 < s) (i : Fin n) : 1+s ≤ rate s i := by
  unfold rate
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (i:ℕ)) hs.le]

theorem rate_pos (hs : 0 < s) (i : Fin n) : 0 < rate s i :=
  lt_of_lt_of_le (by positivity) (rate_lower hs i)

theorem cube_coord (i : Fin n) :
    Measure.map (fun x : Fin n → ℝ => x i) (cube n) = unitM := by
  ext A hA
  have e : (fun x : Fin n → ℝ => x i) ⁻¹' A =
      Set.univ.pi (fun j : Fin n => if j = i then A else Set.univ) := by
    ext x
    simp only [mem_preimage,Set.mem_pi,mem_univ,forall_const]
    constructor
    · intro hx j
      by_cases hj : j = i
      · simpa [hj] using hx
      · simp [hj]
    · intro hx
      simpa using hx i
  rw [Measure.map_apply (measurable_pi_apply i) hA,e,cube,Measure.pi_pi,
    Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem cube_support (n : ℕ) : ∀ᵐ x ∂cube n, ∀ i, x i ∈ Ioo (0:ℝ) 1 := by
  apply ae_all_iff.mpr
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => unitM) (i:=i)).eventually
    (ae_restrict_mem measurableSet_Ioo)

theorem W_measurable (n : ℕ) (s : ℝ) : Measurable (W n s) := by
  unfold W
  fun_prop

theorem W_nonneg (n : ℕ) (hs : 0 < s) : ∀ᵐ x ∂cube n, 0 ≤ W n s x := by
  filter_upwards [cube_support n] with x hx
  exact Finset.sum_nonneg (fun i _ => div_nonneg
    (neg_nonneg.mpr (Real.log_nonpos (hx i).1.le (hx i).2.le)) (rate_pos hs i).le)

theorem coordinate_mean (s : ℝ) (i : Fin n) :
    (∫ x, -Real.log (x i) / rate s i ∂cube n) = 1 / rate s i := by
  have e : (∫ x, Real.log (x i) ∂cube n) = -1 := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable
      Real.measurable_log.aestronglyMeasurable,cube_coord,unitM,
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,integral_log]
    simp
  rw [integral_div,integral_neg,e,neg_neg]

theorem coordinate_integrable (hs : 0 < s) (i : Fin n) :
    Integrable (fun x => -Real.log (x i) / rate s i) (cube n) := by
  by_contra h
  have e := coordinate_mean s i
  rw [integral_undef h] at e
  exact (one_div_pos.mpr (rate_pos hs i)).ne e

theorem W_integrable (n : ℕ) (hs : 0 < s) : Integrable (W n s) (cube n) :=
  integrable_finset_sum _ fun i _ => coordinate_integrable hs i

theorem W_mean (n : ℕ) (hs : 0 < s) : (∫ x, W n s x ∂cube n) = mu n s := by
  unfold W mu
  rw [integral_finset_sum _ (fun i _ => coordinate_integrable hs i),
    ← Nat.Ico_succ_right, Finset.sum_Ico_eq_sum_range, Nat.succ_sub_one,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [coordinate_mean,rate,Nat.cast_add,Nat.cast_one,add_comm 1 (i:ℝ)]

theorem cube_product (n : ℕ) (f : Fin n → ℝ → ℝ) :
    (∫ x, ∏ i, f i (x i) ∂cube n) = ∏ i, ∫ t, f i t ∂unitM := by
  letI : MeasureSpace ℝ := ⟨unitM⟩
  letI : SigmaFinite (volume : Measure ℝ) := (inferInstance : SigmaFinite unitM)
  exact integral_fintype_prod_eq_prod (Fin n) (E:=fun _ => ℝ) f

end Planar.Center
