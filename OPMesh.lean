import OPBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}


theorem mesh {a b : ℝ} (hδ : 0<δ) (hD : 0≤D) (hL : 0≤L) (ha : a≤D*δ^2) :
    ∃ N : ℕ, 0<N ∧ ((N:ℝ)*a + L*((N:ℝ)⁻¹*b))/δ ≤ (D+L)*Real.sqrt |b| + 2*D*δ := by
  let r := Real.sqrt |b|
  let N := ⌈r/δ⌉₊+1
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hn : 0 < N := Nat.succ_pos _
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hl : r ≤ N*δ := by
    apply (div_le_iff₀ hδ).mp
    exact (Nat.le_ceil _).trans (by unfold N;push_cast;linarith)
  have hu : (N:ℝ)*δ ≤ r + 2*δ := by
    have hc := Nat.ceil_lt_add_one (show 0≤r/δ by positivity)
    have ht := (lt_div_iff₀ hδ).mp (show (⌈r/δ⌉₊:ℝ)-1<r/δ by linarith only [hc])
    unfold N
    push_cast
    linarith only [ht]
  have hs : (N:ℝ)⁻¹*b ≤ r*δ := by
    rw [inv_mul_le_iff₀ hn']
    exact (le_abs_self b).trans (le_trans (le_of_eq (Real.sq_sqrt (abs_nonneg b)).symm)
      (show r^2 ≤ (N:ℝ)*(r*δ) by linarith only [mul_le_mul_of_nonneg_left hl hr]))
  refine ⟨N,hn,(div_le_iff₀ hδ).mpr ?_⟩
  change _ ≤ ((D+L)*r+2*D*δ)*δ
  linarith only [mul_le_mul_of_nonneg_left ha hn'.le,mul_le_mul_of_nonneg_left hs hL,
    mul_le_mul_of_nonneg_left hu (mul_nonneg hD hδ.le)]

end Planar.OP
