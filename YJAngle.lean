import YJDual
import YHFeeInt
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YJ
open Ref YH
variable {n : ℕ} {s c d P Q r h : ℝ}


def bill (n : ℕ) (s c r h : ℝ) :=
  max r 0 * price n s c + max (-r) 0 * price n s (-c) - c*h

theorem scalar (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (r h : ℝ) :
    bill n s c r h ≤ fee n s r h ∧
      (fee n s r h = bill n s c r h ↔ h=profile n s c r) := by
  unfold bill profile
  rcases le_total 0 r with hr|hr
  · rw [max_eq_left hr,max_eq_right (neg_nonpos.mpr hr),zero_mul,add_zero,zero_mul,sub_zero]
    exact ⟨fee_le hn hs hc hr h,fee_eq hn hs hc hr h⟩
  · have hh := neg_nonneg.mpr hr
    rw [max_eq_right hr,max_eq_left hh,zero_mul,zero_add,zero_mul,zero_sub,
      ←fee_neg n s r h,←neg_mul_neg c h]
    exact ⟨fee_le hn hs (flip hc) hh (-h),
      (fee_eq hn hs (flip hc) hh (-h)).trans neg_eq_iff_eq_neg⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R H : Ω → ℝ}

def loss (n : ℕ) (s : ℝ) (μ : Measure Ω) (R H : Ω → ℝ) :=
  ∫ ω, fee n s (R ω) (H ω) ∂μ

theorem dual_int (hR : Integrable R μ) (hH : Integrable H μ) (n : ℕ) (s c : ℝ) :
    Integrable (fun ω => bill n s c (R ω) (H ω)) μ :=
  ((hR.pos_part.mul_const _).add (hR.neg.pos_part.mul_const _)).sub (hH.const_mul _)

theorem dual_value (hR : Integrable R μ) (hH : Integrable H μ) (n : ℕ) (s c : ℝ) :
    (∫ ω, bill n s c (R ω) (H ω) ∂μ) =
      gain n s c (plus μ R) (minus μ R) - c*(∫ ω, H ω ∂μ) := by
  have hm : Integrable (fun ω => max (-R ω) 0) μ := hR.neg.pos_part
  unfold bill gain plus minus
  have hu : Integrable (fun ω => max (R ω) 0 * price n s c + max (-R ω) 0 * price n s (-c)) μ :=
    (hR.pos_part.mul_const _).add (hm.mul_const _)
  rw [integral_sub hu (hH.const_mul _),
    integral_add (hR.pos_part.mul_const _) (hm.mul_const _),
    integral_mul_const,integral_mul_const,integral_const_mul]

theorem dual (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hR : Integrable R μ) (hH : Integrable H μ) (hm : (∫ ω, H ω ∂μ)=0) :
    gain n s c (plus μ R) (minus μ R) ≤ loss n s μ R H ∧
    (loss n s μ R H = gain n s c (plus μ R) (minus μ R) ↔
      ∀ᵐ ω ∂μ, H ω = profile n s c (R ω)) := by
  have hi := (fee_int hn hs hR hH).sub (dual_int hR hH n s c)
  have hp : ∀ ω, 0 ≤ fee n s (R ω) (H ω)-bill n s c (R ω) (H ω) :=
    fun ω => sub_nonneg.mpr (scalar hn hs hc _ _).1
  have hi' := integral_nonneg (μ:=μ) (f:=fun ω => fee n s (R ω) (H ω)-bill n s c (R ω) (H ω)) hp
  have he := integral_eq_zero_iff_of_nonneg (f:=fun ω => fee n s (R ω) (H ω)-bill n s c (R ω) (H ω)) hp hi
  rw [integral_sub (fee_int hn hs hR hH) (dual_int hR hH n s c),
    dual_value hR hH,hm,mul_zero,sub_zero] at hi' he
  exact ⟨sub_nonneg.mp hi',sub_eq_zero.symm.trans (he.trans (by
    apply eventually_congr
    filter_upwards with ω
    exact sub_eq_zero.trans (scalar hn hs hc _ _).2))⟩

end Planar.YJ
