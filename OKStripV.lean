import OKFiber


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}


def small (u b d e : ℝ) := |u-1| *e*(u*b+d*(1+b))

theorem strip_mid (hg : γ∈Icc (0:ℝ) 1) (ht : 0<t) (hu : 0<u)
    (hb : 0≤b) (hd : 0≤d) (he : 0≤e) (hs : γ*small u b d e ≤ 1)
    (hx : x∈LB.slice u (γ*side u γ b d t) t) (hq : x 0 ≤ γ*(e*x 1-b)) :
    x 1 ≤ thick t γ (span u b d e) := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hx
  have hp := hg.1
  have h₅ := mul_le_mul (le_abs_self (u-1)) h₂ h₁ (abs_nonneg _)
  have hw : t+γ*b ≤ (1+b)*(t+1) := by
    linarith only [mul_le_mul_of_nonneg_right hg.2 hb,mul_nonneg hb ht.le]
  have hf : side u γ b d t ≤ (u*b+d*(1+b))*(t+1) := by
    unfold side
    linarith only [mul_le_mul_of_nonneg_left hw hd,show 0≤u*b*t by positivity]
  have hi : x 1 ≤ (1+|u-1|)*(t+1)+γ*(u*b+d*(1+b))*(t+1) := by
    linarith only [h₄,h₅,mul_le_mul_of_nonneg_left hf hp,abs_nonneg (u-1)]
  have h₆ : x 0 ≤ γ*(e*((1+|u-1|)*(t+1)+γ*(u*b+d*(1+b))*(t+1))) :=
    hq.trans (mul_le_mul_of_nonneg_left ((sub_le_self _ hb).trans
      (mul_le_mul_of_nonneg_left hi he)) hp)
  have h₇ := mul_le_mul (le_abs_self (u-1)) h₆ h₁ (abs_nonneg _)
  unfold small at hs
  unfold thick span
  linarith only [h₄,h₇,mul_le_mul_of_nonneg_left hf hp,
    mul_le_mul_of_nonneg_right hs (show 0≤γ*(t+1) by positivity),
    show 0≤γ*|u-1| *b*(t+1) by positivity]

theorem diff_tri {A B D : Set E} (ha : IsCompact A) (hd : IsCompact D) :
    volume.real (A \ B) ≤ volume.real (A \ D) + volume.real (D \ B) := by
  refine le_trans (measureReal_mono ?_ ?_) (measureReal_union_le _ _)
  · intro x hx
    by_cases h : x∈D
    · exact Or.inr ⟨h,hx.2⟩
    exact Or.inl ⟨hx.1,h⟩
  exact measure_union_ne_top (measure_ne_top_of_subset diff_subset ha.measure_lt_top.ne)
    (measure_ne_top_of_subset diff_subset hd.measure_lt_top.ne)

end Planar.OK
