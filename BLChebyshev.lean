import BPBase
import BLRealize
import BLTail

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

theorem chebyshev (hf : Law 0 f) (hn : 0 < n) {t r : ℝ} (hr : 0 < r) :
    (mean f + 1 + r ≤ t → survival f t ≤ ((n:ℝ)+1) / r^2) ∧
    (t + r ≤ mean f + 1 → 1 - survival f t ≤ ((n:ℝ)+1) / r^2) := by
  letI := hf.sampling_prob
  let μ := (sampling f).prod noise
  let X := Z (information f)
  let V := fun z => (X z - (mean f+1))^2
  have hs : 0 < 1+(n:ℝ)*0 := by simp
  obtain ⟨hi,h₂,_⟩ := hf.moments hn hs
  have hv : Integrable V μ := (square_center (Z_int hi) (lift_square hi h₂).1 _).1
  have he : (∫ z,V z ∂μ) ≤ (n:ℝ)+1 := by
    have hv' := lift_variance hi h₂
    rw [Z_mean hi] at hv'
    exact hv'.trans_le (add_le_add ((hf.var_sharp hn hs).1.trans_eq (sigma_log n)) le_rfl)
  have ha : Integrable (fun z => tail t (X z)) μ := tail_int (lift_meas hf) t
  constructor
  · intro ht
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    rw [survival,← integral_mul_const]
    refine (integral_mono (ha.mul_const _) hv ?_).trans he
    intro z
    change tail t (X z) * r^2 ≤ (X z - (mean f + 1))^2
    unfold tail
    split
    · rw [one_mul]; exact pow_le_pow_left₀ hr.le (by linarith) _
    rw [zero_mul]; exact sq_nonneg _
  · intro ht
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    have heq : 1 - survival f t = ∫ z, 1 - tail t (X z) ∂μ := by
      rw [integral_sub (integrable_const _) ha,integral_const,measureReal_univ_eq_one,one_smul]
      rfl
    rw [heq,← integral_mul_const]
    refine (integral_mono (((integrable_const (1:ℝ)).sub ha).mul_const _) hv ?_).trans he
    intro z
    change (1 - tail t (X z)) * r^2 ≤ (X z - (mean f + 1))^2
    unfold tail
    split
    · rw [sub_self,zero_mul]; exact sq_nonneg _
    rw [sub_zero,one_mul,sub_sq_comm]
    exact pow_le_pow_left₀ hr.le (by linarith) _

end Planar.BL
