import Z8EPositive
noncomputable section
open Set
namespace Planar.Z8E
set_option maxHeartbeats 800000

variable {K l h d a b x y z c p q w t r m : ℝ} {n : ℕ}


open QC

/-- Analytic hypotheses on the directed covariance integral, prior
to restoring the scale and bounding the scalar normal kernel. -/
structure Covariance (d t x : ℝ) : Prop where
  positive : 0 < t → x ≤ d*sec t
  atZero : t = 0 → x ≤ d/2
  negative : t < 0 → x ≤ d*(Phi (-t)*(1-(-t)*mills (-t)))
  line : t < 0 → ∀ k : ℝ, 0 ≤ k →
    (∀ a ≥ -t, mills (-t)-mills a ≤ k*a) → x ≤ d*k

theorem Covariance.bound (h : Covariance (1-b) t x) (hb : 25/36 ≤ b) (hu : b ≤ 1) :
    x + Phi t - Phi (t/Real.sqrt b) ≤ factor t*(1-b) := by
  rcases lt_trichotomy t 0 with h₁|h₁|h₁
  · have he := negative_factor (x:=x) hb hu (neg_pos.mpr h₁).le
      (fun _ => h.negative h₁) (fun _ => h.line h₁)
    simpa only [neg_neg] using he
  · have hz := h.atZero h₁
    rw [h₁,zero_div]
    norm_num [factor]
    linarith
  exact positive_factor hb hu h₁ (h.positive h₁)

/-- For the original sign, the lower estimate of the regular part
is the Jensen step for the regular second derivative. For the
reflected sign only the two extreme slopes of the kernel enter. -/
structure Remainder (d m t r : ℝ) : Prop where
  basic : r ≤ m
  refine : 1/5 < d → |t| ≤ 1 →
    r ≤ 0.8*m ∨ r ≤ m - second 1.35*(1-Phi |t|)

theorem Remainder.bound (h : Remainder d m t r) : Correction d m t r := by
  refine ⟨h.basic, fun hd ht => ?_⟩
  rcases h.refine hd ht with hl|hr
  · exact Or.inl hl
  right
  apply hr.trans
  apply sub_le_sub_left
  apply mul_le_mul second_check _ _ (by linarith [second_check])
  · split
    · exact half_tail.trans (sub_le_sub_left (QS.Phi_inc.monotone (by assumption)) _)
    exact one_tail.trans (sub_le_sub_left (QS.Phi_inc.monotone ht) _)
  · split <;> norm_num

/-- Interface to the signed-measure part of the argument. Input y
is the discrepancy at the standardized threshold. -/
def Identity (b w m t y : ℝ) : Prop :=
  ∃ x r : ℝ, Covariance (1-b) t x ∧ Remainder (1-b) m t r ∧
    y ≤ x+w*r+Phi t-Phi (t/Real.sqrt b)

theorem Identity.estimate (h : Identity b w m t y) (hb : 25/36 ≤ b) (hu : b ≤ 1) :
    SteinBound (1-b) w m t y := by
  obtain ⟨x,r,hx,hr,hy⟩ := h
  exact ⟨r,hr.bound,by linarith only [hy,hx.bound hb hu]⟩

open ND Dimension

theorem large {C G Z : ℝ → ℝ} {f : Space n → ℝ}
    (hf : Law 0 f) (hn : 2 ≤ n) (hw : w = 1/Real.sqrt n)
    (hb : b = BL.variance f / n)
    (hu : 25/36 ≤ b) (hv : b ≤ 1) (hs : w < b)
    (s : Splits n (1-b) m C G Z)
    (upper : ∀ t, Identity b w m (t*Real.sqrt b) (QC.cdf f t-QC.Phi t))
    (lower : ∀ t, Identity b w m (-t*Real.sqrt b) (QC.Phi t-QC.cdf f t)) :
    QC.kol f ≤ 0.53 * (1/Real.sqrt n + (1-BL.variance f/n)) :=
  high hf hn hw hb rfl hu hv hs s (fun t => (upper t).estimate hu hv)
    (fun t => (lower t).estimate hu hv)

end Planar.Z8E