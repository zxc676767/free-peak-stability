import YJAngle

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YF
open Ref YH YJ
variable {n : ℕ} {s c P Q C : ℝ} {B : ℕ → ℝ → ℝ} {h k : ℕ → ℝ}

variable {d m δ r : ℝ}

theorem slope_bound (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hd : d∈Ioo (-1:ℝ) 1) (r h : ℝ) :
    (d-c)*(YJ.profile n s d r-h) ≤ fee n s r h - YJ.bill n s c r h := by
  have h₁ := mul_le_mul_of_nonneg_left (price_support hn hs hd hc) (le_max_right r 0)
  have h₂ := mul_le_mul_of_nonneg_left (price_support hn hs (YJ.flip hd) (YJ.flip hc))
    (le_max_right (-r) 0)
  have h₃ := (YJ.scalar hn hs hd r h).1
  unfold YJ.bill at h₃ ⊢
  unfold YJ.profile
  linarith only [h₁,h₂,h₃]

theorem profile_anti (hs : 0<1+(n:ℝ)*s) (r : ℝ) :
    AntitoneOn (fun c => YJ.profile n s c r) (Ioo (-1:ℝ) 1) := by
  intro c hc d hd hcd
  exact sub_le_sub
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ((a_strict hs).antitoneOn hc hd hcd) _)
      (le_max_right r 0))
    (mul_le_mul_of_nonneg_left (sub_le_sub_right
      ((a_strict hs).antitoneOn (YJ.flip hd) (YJ.flip hc) (neg_le_neg hcd)) _) (le_max_right (-r) 0))

/-- Stability of the intercept for one scalar absolute-deviation test.
The error term involves only the oscillation of the two quantiles. -/
theorem scalar_stability (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hδ : 0<δ) (hl : c-δ∈Ioo (-1:ℝ) 1) (hr : c+δ∈Ioo (-1:ℝ) 1) (r h : ℝ) :
    δ*|h-YJ.profile n s c r| ≤ fee n s r h-YJ.bill n s c r h +
      δ*(YJ.profile n s (c-δ) r-YJ.profile n s (c+δ) r) := by
  have h₁ := slope_bound hn hs hc hl r h
  have h₂ := slope_bound hn hs hc hr r h
  have h₃ := mul_le_mul_of_nonneg_left
    (profile_anti hs r hl hc (sub_le_self c hδ.le)) hδ.le
  have h₄ := mul_le_mul_of_nonneg_left
    (profile_anti hs r hc hr (le_add_of_nonneg_right hδ.le)) hδ.le
  rw [←abs_of_pos hδ,←abs_mul]
  rw [abs_of_pos hδ]
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

/-- Midpoint lower bound for the loss of a scalar supporting line. -/
theorem price_deficit (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) (hm : m∈Ioo (-1:ℝ) 1) :
    (d-m)*(a n s c-a n s m) ≤
      price n s c + (d-c)*(a n s c-q n s)-price n s d := by
  linarith only [price_support hn hs hc hm,price_support hn hs hm hd]

theorem gain_deficit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hP : 0≤P) (hQ : 0≤Q)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) (hb : Balance n s c P Q) :
    let m := (c+d)/2
    (d-m)*(P*(a n s c-a n s m)+Q*(a n s (-m)-a n s (-c))) ≤
      YJ.gain n s c P Q - YJ.gain n s d P Q := by
  intro m
  have hm : m∈Ioo (-1:ℝ) 1 := by
    unfold m
    exact ⟨by linarith only [hc.1,hd.1],by linarith only [hc.2,hd.2]⟩
  unfold Balance at hb
  unfold YJ.gain
  linarith only [mul_le_mul_of_nonneg_left (price_deficit hn hs hc hd hm) hP,
    mul_le_mul_of_nonneg_left (price_deficit hn hs (YJ.flip hc) (YJ.flip hd) (YJ.flip hm)) hQ,
    congrArg (fun x => (d-c)*x) hb]

end Planar.YF
