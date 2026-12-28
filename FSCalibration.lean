import FSChart
import FSSlopeSmall

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

variable {δ η r : ℝ} {f g : Space 1 → ℝ}
open V.Free

theorem weights_rev (hs : 0 < 1+s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 ≤ l →
      l*Real.exp (-((1+s)*l)) ≤ FSH.base s l + C*energy s l := by
  obtain ⟨B,hb,hb'⟩ := slope_small hs
  let k := 1+s
  change 0 < k at hs
  have hn : 0 ≤ B*Real.exp (2+k)/k := by positivity
  refine ⟨1+k+B*Real.exp (2+k)/k,by positivity,?_⟩
  intro l hl
  have hp : 0 ≤ energy s l := by unfold energy; positivity
  have hw := Real.exp_pos (-(k*l))
  by_cases h : k*l^2 ≤ 2
  · have ht : k*l ≤ 2+k := by
      linarith only [h,mul_le_mul_of_nonneg_left
        (show l ≤ 1+l^2 by nlinarith [sq_nonneg (l-1)]) hs.le]
    have hz : 1 ≤ Real.exp (2+k)*Real.exp (-(k*l)) := by
      rw [← Real.exp_add,Real.one_le_exp_iff];linarith
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (k*l)) hw.le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hm
    have hu : l*Real.exp (-(k*l)) ≤ FSH.base s l + B*Real.exp (2+k)/k*energy s l := by
      unfold FSH.base energy
      change l*Real.exp (-(k*l)) ≤ (1-Real.exp (-(k*l))-FSH.slope s l)/k+
        B*Real.exp (2+k)/k*(Real.exp (-(k*l))*l^2)
      rw [div_mul_eq_mul_div,← add_div,le_div_iff₀ hs]
      linarith only [hb' l hl h,hm,mul_le_mul_of_nonneg_left hz (mul_nonneg hb (sq_nonneg l))]
    exact hu.trans (add_le_add_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (show 0 ≤ 1+k by positivity)) hp) _)
  have hh : l ≤ (1+k)*l^2 := by nlinarith [sq_nonneg (l-1)]
  refine (mul_le_mul_of_nonneg_right hh hw.le).trans ?_
  rw [mul_assoc,mul_comm (l^2)]
  exact le_add_of_nonneg_of_le (FSH.base_nn hs hl)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hn) hp)

theorem Mix.rev (h : Mix s R α β A) (hs : 0 < 1+s)
    (hb : ∀ l : ℝ, 0 ≤ l → l*Real.exp (-((1+s)*l)) ≤ FSH.base s l + b*energy s l) :
    FS.bias s R ≤ intercept s α A + b*FS.cost s R := by
  rw [intercept,(h.bias hs).2,(h.cost hs).2,add_assoc,← integral_const_mul,
    ← integral_add (h.int_base hs) ((h.cost hs).1.const_mul b)]
  exact add_le_add_left (integral_mono (h.bias hs).1 ((h.int_base hs).add
    ((h.cost hs).1.const_mul b)) (fun u => hb _ (h.nn u))) _

theorem calibration (hs : 0 < 1+s) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {f : Space 1 → ℝ} (X : Chart s f), 0 ≤ X.q ∧ X.q+(1+s)*X.d^2=(1+s)*V.errorV s f ∧
      0 ≤ X.h ∧ |X.h-(1+s)*X.d| ≤ C*X.q := by
  obtain ⟨B,hb,hb'⟩ := weights_rev hs
  have hp : 0 ≤ factor s := mul_nonneg hs.le (Real.exp_pos _).le
  refine ⟨factor s+B,add_nonneg hp hb,?_⟩
  intro f X
  obtain ⟨hl,_,hl',_,hl''⟩ := X.L.mix.param hs
  obtain ⟨hr,_,hr',_,hr''⟩ := X.J.mix.param hs
  obtain ⟨_,he,hq⟩ := stats X.hf hs X.L.mix.adm X.J.mix.adm X.total
  have hq' := add_nonneg hl' hr'
  refine ⟨hq',hq,add_nonneg hl hr,?_⟩
  rw [Chart.d,← he,Chart.h,Arm.a,Arm.a,Chart.q,abs_le]
  constructor
  · linarith only [X.L.mix.rev hs hb',X.J.mix.rev hs hb',mul_nonneg hp hq']
  linarith only [hl'',hr'',mul_nonneg hb hq']

end Planar.FS
