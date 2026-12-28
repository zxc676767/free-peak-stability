import YJBase
import YHResult
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YJ
open Ref YH
variable {n : ℕ} {s c d P Q r h : ℝ}


def gain (n : ℕ) (s c P Q : ℝ) := P*price n s c + Q*price n s (-c)
def profile (n : ℕ) (s c r : ℝ) :=
  max r 0 * (a n s c - q n s) - max (-r) 0 * (a n s (-c) - q n s)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R H : Ω → ℝ}

def plus (μ : Measure Ω) (R : Ω → ℝ) := ∫ ω, max (R ω) 0 ∂μ
def minus (μ : Measure Ω) (R : Ω → ℝ) := ∫ ω, max (-R ω) 0 ∂μ

theorem plus_nn (μ : Measure Ω) (R : Ω → ℝ) : 0≤plus μ R :=
  integral_nonneg fun _ => le_max_right _ _
theorem minus_nn (μ : Measure Ω) (R : Ω → ℝ) : 0≤minus μ R :=
  integral_nonneg fun _ => le_max_right _ _

theorem parts (hR : Integrable R μ) :
    plus μ R + minus μ R = (∫ ω, |R ω| ∂μ) ∧
    plus μ R - minus μ R = (∫ ω, R ω ∂μ) := by
  unfold plus minus
  have hp : Integrable (fun ω => max (R ω) 0) μ := hR.pos_part
  have hm : Integrable (fun ω => max (-R ω) 0) μ := hR.neg.pos_part
  rw [←integral_add hp hm,←integral_sub hp hm]
  constructor
  · apply integral_congr_ae
    filter_upwards with ω
    rcases le_total 0 (R ω) with he|he
    · simp [max_eq_left he,max_eq_right (neg_nonpos.mpr he),abs_of_nonneg he]
    · simp [max_eq_right he,max_eq_left (neg_nonneg.mpr he),abs_of_nonpos he]
  · apply integral_congr_ae
    filter_upwards with ω
    rcases le_total 0 (R ω) with he|he
    · simp [max_eq_left he,max_eq_right (neg_nonpos.mpr he)]
    · simp [max_eq_right he,max_eq_left (neg_nonneg.mpr he)]

theorem profile_int (hR : Integrable R μ) (n : ℕ) (s c : ℝ) :
    Integrable (fun ω => profile n s c (R ω)) μ :=
  (hR.pos_part.mul_const _).sub (hR.neg.pos_part.mul_const _)

theorem centered_iff (hR : Integrable R μ) :
    (∫ ω, profile n s c (R ω) ∂μ) = 0 ↔ Balance n s c (plus μ R) (minus μ R) := by
  unfold profile plus minus Balance
  have hm : Integrable (fun ω => max (-R ω) 0) μ := hR.neg.pos_part
  rw [integral_sub (hR.pos_part.mul_const _) (hm.mul_const _),
    integral_mul_const,integral_mul_const,sub_eq_zero]

end Planar.YJ
