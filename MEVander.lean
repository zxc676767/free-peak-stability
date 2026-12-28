import MTOrders

/-! A Vandermonde recurrence by one column operation and one
cofactor expansion. No distinctness condition is needed for the identity. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {R S D w : ℝ → ℝ} {s x y : ℝ} {q : ℕ → ℝ}
  {m n j k : ℕ}

open Matrix

def powers (v : ℕ → ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => v i.val ^ j.val

theorem powers_next (v : ℕ → ℝ) (k : ℕ) :
    (powers v (k+1)).det = (powers v k).det * ∏ i ∈ Finset.range k, (v k - v i) := by
  let A := powers v (k+1)
  let B : Matrix (Fin (k+1)) (Fin (k+1)) ℝ := Matrix.of fun i =>
    Fin.cons (1:ℝ) (fun j : Fin k => (v i.val-v k) * v i.val ^ j.val)
  have hd : A.det = B.det := by
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => v k)
    · intro i; simp [A,B,powers]
    intro i j
    simp only [A,B,powers,Matrix.of_apply,Fin.cons_succ,Fin.val_succ,Fin.coe_castSucc,pow_succ]
    ring
  have hz (j : Fin (k+1)) (hj : j ≠ 0) : B (Fin.last _) j = 0 := by
    obtain ⟨j,rfl⟩ := j.eq_succ_of_ne_zero hj
    simp [B]
  have he : B.submatrix (Fin.last k).succAbove (0 : Fin (k+1)).succAbove =
      Matrix.of (fun i j : Fin k => (v i.val-v k) * powers v k i j) := by
    ext i j
    simp [B,powers]
  have hp : ∏ i : Fin k, (v i.val-v k) = (-1:ℝ)^k * ∏ i ∈ Finset.range k, (v k-v i) := by
    rw [← Fin.prod_univ_eq_prod_range]
    simp_rw [show ∀ i : Fin k, v i.val-v k = -1 * (v k-v i.val) by intro i; ring]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change A.det = _
  rw [hd,Matrix.det_succ_row _ (Fin.last _),Finset.sum_eq_single 0 _ (by simp),he,
    Matrix.det_mul_column,hp,show B (Fin.last _) 0 = 1 by simp [B],Fin.val_last,Fin.val_zero,
    add_zero,mul_one,← mul_assoc,← mul_assoc,← pow_add,← two_mul,pow_mul]
  · norm_num; ring
  intro j _ hj
  rw [hz _ hj,mul_zero,zero_mul]

end Planar.MT
