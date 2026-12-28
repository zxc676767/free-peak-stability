import BPArc
import BPLaplace
import RefAllTilt

/-! The inverse time change and the candidate radial reference density on its open domain. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

open Center

def interval (s : ℝ) := {t : ℝ | 0 < t ∧ s*t < 1}
def time (s t : ℝ) := if s = 0 then t else -Real.log (1-s*t)/s
def psi (s t : ℝ) := Real.exp (-time s t)
def radial (n : ℕ) (s t : ℝ) := (n:ℝ)*normC n s*t^(n-1)
def U_law (n : ℕ) (s : ℝ) : Measure ℝ :=
  (volume.restrict (interval s)).withDensity (fun t => ENNReal.ofReal (radial n s t * psi s t))

theorem interval_meas (s : ℝ) : MeasurableSet (interval s) :=
  measurableSet_Ioi.inter (measurableSet_lt (measurable_const.mul measurable_id) measurable_const)

theorem time_meas (s : ℝ) : Measurable (time s) := by
  unfold time
  by_cases h : s = 0
  · simpa only [if_pos h] using (measurable_id' : Measurable (fun t : ℝ => t))
  simp only [if_neg h]
  fun_prop

theorem psi_meas (s : ℝ) : Measurable (psi s) := (time_meas s).neg.exp

theorem psi_formula (hx : x ∈ interval s) :
    psi s x = if s = 0 then Real.exp (-x) else (1-s*x)^(1/s) := by
  by_cases h : s = 0
  · simp [psi,time,h]
  rw [psi,time,if_neg h,if_neg h,Real.rpow_def_of_pos (sub_pos.mpr hx.2)]
  congr 1
  ring

theorem time_T (s y : ℝ) : time s (T s y) = y := by
  by_cases h : s = 0
  · simp [time,T,h]
  rw [time,if_neg h,T,if_neg h,mul_div_cancel₀ _ h,sub_sub_cancel,Real.log_exp,
    neg_mul,neg_neg,mul_div_cancel_left₀ _ h]

theorem T_time (hx : x ∈ interval s) : T s (time s x) = x := by
  obtain ⟨y,_,rfl⟩ := reach hx.1 hx.2
  rw [time_T]

theorem time_le (hx : x ∈ interval s) : time s x ≤ y ↔ x ≤ T s y := by
  rw [← (T_strict s).le_iff_le,T_time hx]

theorem radial_meas (n : ℕ) (s : ℝ) : Measurable (radial n s) := by unfold radial; fun_prop

theorem radial_nn (hs : 0 < 1+(n:ℝ)*s) (hx : 0 < x) : 0 ≤ radial n s x :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (tilted_exact hs).1.le) (pow_nonneg hx.le _)

theorem radial_int (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hx : 0 < x) :
    (∫⁻ t in Ioc 0 x, ENNReal.ofReal (radial n s t)) = ENNReal.ofReal (normC n s*x^n) := by
  have hi : IntegrableOn (radial n s) (Ioc 0 x) :=
    (show Continuous (radial n s) by unfold radial; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he := ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => radial_nn hs ht.1)
  rw [← he]
  congr 1
  unfold radial
  rw [← intervalIntegral.integral_of_le hx.le,intervalIntegral.integral_const_mul,integral_pow,
    Nat.sub_add_cancel hn,zero_pow hn.ne',sub_zero,← Nat.cast_succ,
    show (n-1).succ = n by omega]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  ring

end Planar.BP

