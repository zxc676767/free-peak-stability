import Z8FConcave
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8F
open ND Dimension CX Z7
set_option maxHeartbeats 900000
variable {n : ℕ} {f : Space n → ℝ} {a b c u v t x y z w r : ℝ} {g : ℝ → ℝ}


theorem Mix.norm (h : Mix g) (nn : ∀ t, 0 ≤ g t) (t d : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    g t * g (t+d*(z+w)) ≤ g (t+d*z)*g (t+d*w) := by
  rcases hz.eq_or_lt with e|hz
  · simp [← e]
  rcases hw.eq_or_lt with e|hw
  · simp [← e, mul_comm]
  let a := w/(z+w)
  let b := z/(z+w)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have he : a+b=1 := by unfold a b; rw [← add_div, add_comm w z, div_self (by positivity)]
  let y := t+d*(z+w)
  have h₁ := h ha hb he t y
  have h₂ := h hb ha ((add_comm b a).trans he) t y
  rw [show a*t+b*y=t+d*z by unfold a b y;field_simp;ring] at h₁
  rw [show b*t+a*y=t+d*w by unfold a b y;field_simp;ring] at h₂
  have h₃ := mul_le_mul h₁ h₂ (mul_nonneg (Real.rpow_nonneg (nn _) _) (Real.rpow_nonneg (nn _) _)) (nn _)
  rcases (nn t).eq_or_lt with e|ht
  · rw [← e,zero_mul]; exact mul_nonneg (nn _) (nn _)
  rcases (nn y).eq_or_lt with e|hy
  · change g t * g y ≤ _
    rw [← e,mul_zero]; exact mul_nonneg (nn _) (nn _)
  rw [mul_mul_mul_comm, ← Real.rpow_add ht, ← Real.rpow_add hy, he, add_comm b a, he,
    Real.rpow_one,Real.rpow_one] at h₃
  exact h₃

theorem Mix.int (h : Mix g) (hm : Measurable g) (hi : Integrable g)
    (nn : ∀ t, 0 ≤ g t) (bd : ∀ t, g t ≤ 1)
    {D : ℝ → Set ℝ} (hd : ∀ t, MeasurableSet (D t))
    (hc : ∀ {a b x y u v : ℝ}, 0 < a → 0 < b → u ∈ D x → v ∈ D y →
      a*u+b*v ∈ D (a*x+b*y)) :
    Mix (fun t => ∫ u in D t, g u) := by
  let G := fun t => (D t).indicator g
  have mn (t : ℝ) : Measurable (G t) := hm.indicator (hd _)
  have n (t u : ℝ) : 0 ≤ G t u := indicator_nonneg (fun u _ => nn u) _
  have bb (t : ℝ) : BddAbove (range (G t)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact (indicator_le_self' (fun u _ => nn u) _).trans (bd _)
  have it (t : ℝ) : Integrable (G t) := hi.indicator (hd t)
  intro a b ha hb he x y
  simp only [← integral_indicator (hd _)]
  apply PL.prekopa ha hb he (mn _) (mn _) (mn _) (n _) (n _) (n _) (bb _) (bb _) (it _) (it _) (it _)
  intro u v
  by_cases hu : u ∈ D x
  · by_cases hv : v ∈ D y
    · simp only [G,indicator_of_mem hu,indicator_of_mem hv,indicator_of_mem (hc ha hb hu hv)]
      exact h ha hb he _ _
    · have eg : G y v = 0 := indicator_of_not_mem hv _
      rw [eg,Real.zero_rpow hb.ne',mul_zero];exact n _ _
  have eg : G x u = 0 := indicator_of_not_mem hu _
  rw [eg,Real.zero_rpow ha.ne',zero_mul];exact n _ _

end Planar.Z8F