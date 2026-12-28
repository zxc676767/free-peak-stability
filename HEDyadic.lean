import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Finset.Nat

noncomputable section
open MeasureTheory Set Filter
open scoped Classical

namespace Planar.HE

/-- The dyadic term present at a point when the normalized threshold is exceeded. -/
def cost (i : ℕ) (h x : ℝ) := if (2:ℝ)^i * h < |x| then (2:ℝ)^i * |x| else 0

theorem cost_nonneg (i : ℕ) (h x : ℝ) : 0 ≤ cost i h x := by
  unfold cost
  split <;> positivity

/-- Compare an initial sum with the full geometric progression, and with the
progression ending at its last contributing threshold. -/
theorem cost_progression {ρ h : ℝ} (hρ : 0 < ρ) (hh : ρ ≤ h) (x : ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m, cost i h x) ≤ (2:ℝ)^m * |x| ∧
    (∑ i ∈ Finset.range m, cost i h x) ≤ 2*x^2/ρ := by
  induction m with
  | zero => simp; positivity
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    by_cases hi : (2:ℝ)^m * h < |x|
    · rw [cost, if_pos hi]
      have hp := (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^m)).trans hi.le
      have hs := mul_le_mul_of_nonneg_right hp (abs_nonneg x)
      rw [← sq,sq_abs] at hs
      refine ⟨by linarith only [ih.1], ?_⟩
      apply (add_le_add_right ih.1 ((2:ℝ)^m*|x|)).trans
      rw [le_div_iff₀ hρ]
      linarith only [hs]
    · rw [cost,if_neg hi,add_zero]
      have hp : (0:ℝ) ≤ 2^m*|x| := by positivity
      exact ⟨by linarith only [ih.1,hp],ih.2⟩

theorem cost_sum {ρ h : ℝ} (hρ : 0 < ρ) (hh : ρ ≤ h) (x : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.Ico N (2*N), cost i h x) ≤ 2*x^2/ρ := by
  have hs : Finset.Ico N (2*N) ⊆ Finset.range (2*N) :=
    fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => cost_nonneg i h x)).trans
    (cost_progression hρ hh x _).2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f h : α → ℝ} {ρ : ℝ}

/-- There is a threshold in each dyadic window that makes the clipped
first moment small. The measure need not be finite. -/
theorem dyadic_clip_ae (hf : Measurable f) (hi : Integrable (fun x => (f x)^2) μ)
    (hh : Measurable h) (hρ : 0<ρ) (hl : ∀ᵐ x ∂μ, ρ ≤ h x) {N : ℕ} (hN : 1≤N) :
    ∃ i ∈ Finset.Ico N (2*N), let R := (2:ℝ)^i
      (∫ x, if R*h x < |f x| then R*|f x| else 0 ∂μ) ≤
        2*(∫ x, (f x)^2 ∂μ)/(ρ*N) := by
  let g := fun (i : ℕ) x => cost i (h x) (f x)
  have hv : Integrable (fun x => 2*(f x)^2/ρ) μ := (hi.const_mul 2).div_const ρ
  have hg (i : ℕ) : Integrable (g i) μ := by
    apply hv.mono'
    · have hm : Measurable (g i) := by
        unfold g cost
        have hf' : Measurable (fun x => |f x|) := continuous_abs.measurable.comp hf
        exact Measurable.ite (measurableSet_lt (measurable_const.mul hh) hf')
          (measurable_const.mul hf') measurable_const
      exact hm.aestronglyMeasurable
    refine hl.mono (fun x hx => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (cost_nonneg i (h x) (f x))]
    have hu := (cost_progression hρ hx (f x) (i+1)).2
    rw [Finset.sum_range_succ] at hu
    exact (le_add_of_nonneg_left (Finset.sum_nonneg (fun j _ => cost_nonneg j (h x) (f x)))).trans hu
  have hne : (Finset.Ico N (2*N)).Nonempty := ⟨N, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let B := 2*(∫ x, (f x)^2 ∂μ)/(ρ*N)
  refine Finset.exists_le_of_sum_le (f:=fun i => ∫ x, g i x ∂μ) (g:=fun _ => B) hne ?_
  rw [← integral_finset_sum _ (fun i _ => hg i),Finset.sum_const,Nat.card_Ico,
    show 2*N-N=N by omega,nsmul_eq_mul]
  refine (integral_mono_ae (integrable_finset_sum _ (fun i _ => hg i)) hv
    (hl.mono (fun x hx => cost_sum hρ hx (f x) N))).trans ?_
  rw [integral_div,integral_const_mul]
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  unfold B
  exact le_of_eq (by field_simp;ring)

theorem dyadic_clip (hf : Measurable f) (hi : Integrable (fun x => (f x)^2) μ)
    (hh : Measurable h) (hρ : 0<ρ) (hl : ∀ x, ρ ≤ h x) {N : ℕ} (hN : 1≤N) :
    ∃ i ∈ Finset.Ico N (2*N), let R := (2:ℝ)^i
      (∫ x, if R*h x < |f x| then R*|f x| else 0 ∂μ) ≤
        2*(∫ x, (f x)^2 ∂μ)/(ρ*N) :=
  dyadic_clip_ae hf hi hh hρ (Eventually.of_forall hl) hN

end Planar.HE
