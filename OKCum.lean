import OKTail

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {e : ℝ}

def span (u b d e : ℝ) := 1+|u-1| *e*(1+|u-1|)+u*b+d*(1+b)+|u-1| *b

theorem span_nn (hu : 0<u) (hb : 0≤b) (hd : 0≤d) (he : 0≤e) : 0≤span u b d e := by
  unfold span
  positivity

theorem strip_high (hg : γ∈Icc (0:ℝ) 1) (ht : 0<t) (hu : 0<u)
    (hb : 0≤b) (hd : 0≤d) (he : 0≤e)
    (hx : x∈LB.slice u γ t) (hq : x 0 ≤ γ*(e*x 1-b)) :
    x 1 ≤ thick t γ (span u b d e) := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hx
  have h₅ := mul_le_mul (le_abs_self (u-1)) h₂ h₁ (abs_nonneg _)
  have hp : x 1 ≤ (1+|u-1|)*(t+1) := by
    linarith only [h₄,h₅,hg.2,abs_nonneg (u-1)]
  have h₆ : x 0 ≤ γ*(e*((1+|u-1|)*(t+1))) :=
    hq.trans (mul_le_mul_of_nonneg_left ((sub_le_self _ hb).trans
      (mul_le_mul_of_nonneg_left hp he)) hg.1)
  have h₇ := mul_le_mul (le_abs_self (u-1)) h₆ h₁ (abs_nonneg _)
  have hf : 1+|u-1| *e*(1+|u-1|) ≤ span u b d e := by
    unfold span
    exact le_trans (le_add_of_nonneg_right (by positivity))
      (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))
  unfold thick
  linarith only [h₄,h₇,mul_nonneg hg.1 ht.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hg.1) (by positivity : 0≤t+1)]

theorem strip_low (hg : γ∈Icc (0:ℝ) 1) (ht : 0<t) (hu : 0<u)
    (hb : 0≤b) (hd : 0≤d) (he : 0≤e)
    (hx : x∈tilted u γ b e d t) (hq : x 0 ≤ 0) :
    x 1 ≤ thick t γ (span u b d e) := by
  have hp := hg.1
  rw [mem_tilt hp he (by positivity)] at hx
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hx
  have hz : -x 0≤γ*b := by linarith only [h₁,mul_nonneg hp (mul_nonneg he h₃)]
  have h₅ := mul_le_mul (neg_le_abs (u-1)) hz (neg_nonneg.mpr hq) (abs_nonneg _)
  have hw : t+γ*b ≤ (1+b)*(t+1) := by
    linarith only [mul_le_mul_of_nonneg_right hg.2 hb,mul_nonneg hb ht.le]
  have hf : u*b+d*(1+b)+|u-1| *b ≤ span u b d e := by
    unfold span
    linarith only [show 0≤|u-1| *e*(1+|u-1|) by positivity]
  unfold side at h₄
  unfold thick
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hd) hp,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hp) (by positivity : 0≤t+1),
    show 0≤γ*(u*b+|u-1| *b)*t by positivity]

end Planar.OK
