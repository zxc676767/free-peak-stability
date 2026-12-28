import MKCount
import MTIntegral

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


theorem System.pos_mom (h : System I n w η k) (hr : Adm I R) (hp : ∀ t ∈ I, 0 < R t) :
    0 < mom I n w (η 0) R := by
  have e : ∀ t ∈ I, 0 < η 0 t * R t ^ n * w t := by
    intro t ht
    rw [h.unit t ht,one_mul]
    exact mul_pos (pow_pos (hp _ ht) _) (h.wp _ ht)
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ (h.mom_int (Nat.zero_le _) hr)).mpr
  · exact (h.dom.isOpen.measure_pos volume h.dom.nonempty).trans_le
      (measure_mono fun t ht => ⟨(e _ ht).ne',ht⟩)
  · filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
    exact (e _ ht).le

theorem System.uniform (h : System I n w η k) :
    ∃ C : ℝ, 0 < C ∧ ∀ R, Adm I R → mom I n w (η 0) R = 1 → ∀ t ∈ I, R t ≤ C*(1+t) := by
  obtain ⟨a,ha⟩ := h.dom.nonempty
  have ap := h.dom.pos a ha
  let U := fun t => min t a
  have hu : Adm I U := kernel_adm h.dom ap.le
  have hp := h.pos_mom hu (fun t ht => lt_min (h.dom.pos t ht) ap)
  let B := max 1 (a^n / mom I n w (η 0) U)
  have bp : 0 < B := lt_max_of_lt_left one_pos
  have dp := div_pos bp ap
  refine ⟨B + B/a,by positivity,?_⟩
  intro R hr hm t ht
  have he : R a ^ n * mom I n w (η 0) U ≤ a ^ n * mom I n w (η 0) R := by
    unfold mom
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_mono_ae ((h.mom_int (Nat.zero_le _) hu).integrable.const_mul _)
      ((h.mom_int (Nat.zero_le _) hr).integrable.const_mul _)
    filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with x hx
    have h₁ : R a * U x ≤ a * R x := by
      unfold U
      rcases lt_or_ge x a with hl|hl
      · rw [min_eq_left hl.le,mul_comm]
        exact hr.ratio h.dom hx ha hl
      · rw [min_eq_right hl,mul_comm]
        exact mul_le_mul_of_nonneg_left (hr.mono ha hx hl) ap.le
    rw [h.unit x hx,one_mul,one_mul,← mul_assoc,← mul_assoc,← mul_pow,← mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (hr.nn _ ha) (hu.nn _ hx)) h₁ n) (h.wp _ hx).le
  rw [hm,mul_one] at he
  have hB : R a ≤ B := by
    rcases le_total (R a) 1 with h1|h1
    · exact h1.trans (le_max_left _ _)
    exact (le_self_pow₀ h1 h.dim.ne').trans (((le_div_iff₀ hp).mpr he).trans (le_max_right _ _))
  have hu' := h.dom.pos _ ht
  rcases le_or_gt t a with he'|he'
  · exact ((hr.mono ht ha he').trans hB).trans
      (by nlinarith only [dp,mul_pos (add_pos bp dp) hu'])
  have h1 : R t ≤ B/a * t := by
    rw [div_mul_eq_mul_div,le_div_iff₀' ap,mul_comm B]
    exact (hr.ratio h.dom ha ht he').trans (mul_le_mul_of_nonneg_left hB hu'.le)
  exact h1.trans (by nlinarith only [bp,dp,mul_pos bp hu'])

end Planar.MT
