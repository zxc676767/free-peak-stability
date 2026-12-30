import Z9SBase
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology Classical
namespace Planar.Z9
open Z9S Z8L ND Dimension
set_option maxHeartbeats 1400000
variable {D P Q : Measure ℝ} {p q h k X : ℝ → ℝ} {a b m w t x y : ℝ}

def wt (D : Measure ℝ) (p : ℝ → ℝ) := D.withDensity (fun x => ENNReal.ofReal (p x))

theorem wt_iff (hp : Measurable p) (hn : ∀ x, 0 ≤ p x) :
    Integrable h (wt D p) ↔ Integrable (fun x => h x * p x) D := by
  rw [wt,integrable_withDensity_iff hp.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hn _)]

theorem wt_int (hp : Measurable p) (hn : ∀ x, 0 ≤ p x) (h : ℝ → ℝ) :
    (∫ x, h x ∂wt D p) = ∫ x, h x*p x ∂D := by
  rw [wt,integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,mul_comm]

theorem wt_mass (hp : Measurable p) (hn : ∀ x, 0 ≤ p x) :
    (wt D p).real univ = ∫ x, p x ∂D := by
  simpa using (wt_int (D:=D) hp hn (fun _ => 1))

theorem wt_finite (hi : Integrable p D) : IsFiniteMeasure (wt D p) :=
  isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral

theorem wt_ae (hp : Measurable p) : ∀ᵐ x ∂wt D p, 0 < p x := by
  rw [wt,ae_withDensity_iff hp.ennreal_ofReal]
  exact Eventually.of_forall (fun x hx => ENNReal.ofReal_pos.mp (pos_of_ne_zero hx))

def partP (p : ℝ → ℝ) (x : ℝ) := max (p x) 0
def partN (p : ℝ → ℝ) (x : ℝ) := max (-p x) 0

theorem pms (hp : Measurable p) : Measurable (partP p) := hp.max measurable_const
theorem nms (hp : Measurable p) : Measurable (partN p) := hp.neg.max measurable_const
theorem pnn (x : ℝ) : 0 ≤ partP p x := le_max_right _ _
theorem nnn (x : ℝ) : 0 ≤ partN p x := le_max_right _ _
theorem part_sub (p : ℝ → ℝ) (x : ℝ) : partP p x - partN p x = p x := by
  unfold partP partN
  rcases le_total (p x) 0 with h|h <;> simp [max_eq_left,max_eq_right,h,neg_nonneg,neg_nonpos]

theorem part_i (hi : Integrable p D) :
    Integrable (partP p) D ∧ Integrable (partN p) D := by
  exact ⟨hi.sup (integrable_zero _ _ _),hi.neg.sup (integrable_zero _ _ _)⟩

theorem part_mul (hp : Measurable p) (hh : Measurable h)
    (hi : Integrable (fun x => h x*p x) D) :
    Integrable (fun x => h x*partP p x) D ∧ Integrable (fun x => h x*partN p x) D := by
  constructor
  · apply hi.norm.mono' (hh.mul (pms hp)).aestronglyMeasurable
    filter_upwards with x
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pnn _)]
    exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _)
  apply hi.norm.mono' (hh.mul (nms hp)).aestronglyMeasurable
  filter_upwards with x
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nnn _)]
  exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (abs_nonneg _)

theorem part_integral (hp : Measurable p) (hh : Measurable h)
    (hi : Integrable (fun x => h x*p x) D) :
    (∫ x, h x*partP p x ∂D) - (∫ x, h x*partN p x ∂D) = ∫ x, h x*p x ∂D := by
  obtain ⟨i,j⟩ := part_mul hp hh hi
  rw [← integral_sub i j]
  simp only [← mul_sub,part_sub]

end Planar.Z9
