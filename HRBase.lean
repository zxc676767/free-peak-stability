import BLModel
import BPLaplace
import Remark83

/-! The admissible Rényi orders. Integrability follows from the
centered estimate, separately from the extremal comparisons. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.HR
open Dimension ND CX BL
variable {n : ℕ} {s q m a c k : ℝ} {f g l u : Space n → ℝ} {P : Prop}

def momentY (f : Space n → ℝ) (q : ℝ) :=
  ∫ x, Real.exp ((1-q)*information f x) ∂sampling f

def momentZ (f : Space n → ℝ) (q : ℝ) :=
  ∫ z, Real.exp ((1-q)*Z (information f) z) ∂(sampling f).prod noise

/-- Rényi gap with the Shannon convention at order one. -/
def gap (f : Space n → ℝ) (q : ℝ) :=
  if q = 1 then -(∫ x, f x * Real.log (f x)) + Real.log (M f) else
  Real.log (∫ x, (f x)^q) / (1-q) + Real.log (M f)

theorem intY (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : max 0 (-(n:ℝ)*s) < q) :
    Integrable (fun x => Real.exp ((1-q)*information f x)) (sampling f) := by
  obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hq
  have ha : 1-q < min (1+s) (1+(n:ℝ)*s) := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    refine lt_min ?_ (by linarith)
    rcases le_total 0 s with h'|h'
    · linarith
    · nlinarith
  refine ((h.exponential hn hs ha).1.const_mul (Real.exp ((1-q)*mean f))).congr ?_
  filter_upwards with x
  rw [← Real.exp_add,mean]
  congr 1; ring

theorem intZ (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : max 0 (-(n:ℝ)*s) < q) :
    Integrable (fun z => Real.exp ((1-q)*Z (information f) z)) ((sampling f).prod noise) := by
  simp only [Z,mul_add,Real.exp_add]
  exact (intY h hn hs hq).mul_prod (BP.noise_exp_int (sub_lt_self 1 (max_lt_iff.mp hq).1))

theorem Y_pos (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : max 0 (-(n:ℝ)*s) < q) : 0 < momentY f q := by
  letI := h.sampling_prob
  apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) (intY h hn hs hq)).mpr
  exact (show 0 < sampling f univ by simp).trans_le
    (measure_mono fun _ _ => (Real.exp_pos _).ne')

theorem Z_eq_Y (h : Law s f) (hq : 0 < q) : momentZ f q = momentY f q / q := by
  letI := h.sampling_prob
  simp only [momentZ,momentY,Z,mul_add,Real.exp_add]
  rw [integral_prod_mul (fun x => Real.exp ((1-q)*information f x))
    (fun t => Real.exp ((1-q)*t)),BP.noise_exp (sub_lt_self 1 hq),
    sub_sub_cancel,mul_one_div]

theorem Y_eq_power (h : Law s f) (hq : 0 < q) :
    momentY f q = M f ^ (1-q) * ∫ x, (f x)^q := by
  rw [momentY,sampling,integral_withDensity_eq_integral_toReal_smul
    h.usc.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (h.nonneg x),smul_eq_mul]
  rcases (h.nonneg x).eq_or_lt with hx|hx
  · rw [← hx,Real.zero_rpow hq.ne',zero_mul,mul_zero]
  rw [information,Real.log_div h.M_eq.1.ne' hx.ne',Real.rpow_def_of_pos hx,
    Real.rpow_def_of_pos h.M_eq.1,← Real.exp_add]
  nth_rw 1 [← Real.exp_log hx]
  rw [← Real.exp_add]
  congr 1; ring

theorem power_pos (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : max 0 (-(n:ℝ)*s) < q) : 0 < ∫ x, (f x)^q := by
  have hp := Y_pos h hn hs hq
  rw [Y_eq_power h (max_lt_iff.mp hq).1] at hp
  exact pos_of_mul_pos_right hp (Real.rpow_pos_of_pos h.M_eq.1 _).le

theorem power_int (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : max 0 (-(n:ℝ)*s) < q) : Integrable (fun x => (f x)^q) := by
  by_contra he
  exact (power_pos h hn hs hq).ne' (integral_undef he)

theorem Z_eq_power (h : Law s f) (hq : 0 < q) :
    momentZ f q = M f ^ (1-q) / q * ∫ x, (f x)^q := by
  rw [Z_eq_Y h hq,Y_eq_power h hq,div_mul_eq_mul_div]

end Planar.HR
