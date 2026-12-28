import MECheb
import MEVander
import MSOrientation

/-! Equally spaced time nodes. Consecutive row differences turn the
matrix into a scaled Vandermonde, also for the Shannon test: its
successive increments are already one. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {R S D w : ℝ → ℝ} {s x y : ℝ} {q : ℕ → ℝ}
  {m n j k : ℕ}

open Matrix

def mesh (s : ℝ) (m : ℕ) (i : Fin m) := Ref.T s ((i.val:ℝ)+1)

theorem mesh_strict (s : ℝ) (m : ℕ) : StrictMono (mesh s m) := by
  intro i j hij
  exact Ref.T_strict s (add_lt_add_right (Nat.cast_lt.mpr hij) _)

theorem mesh_mem (s : ℝ) (m : ℕ) (i : Fin m) : mesh s m i ∈ BP.interval s := by
  refine ⟨Ref.T_pos s (by positivity),?_⟩
  by_cases h : s = 0
  · simp [h]
  rw [mesh,Ref.T,if_neg h,mul_div_cancel₀ _ h]
  exact sub_lt_self _ (Real.exp_pos _)

def baseExp (r : ℝ) := Real.exp (1-r)
def increment (r : ℝ) := if r = 1 then 1 else baseExp r * (baseExp r-1)

theorem wave_step (r : ℝ) (j : ℕ) :
    wave r ((j:ℝ)+1+1) = increment r * baseExp r ^ j + wave r ((j:ℝ)+1) := by
  by_cases h : r = 1
  · simp [wave,increment,h,baseExp,add_comm]
  simp only [wave,increment,baseExp,if_neg h,← Real.exp_nat_mul,
    mul_add,mul_one,Real.exp_add,mul_comm (1-r) (j:ℝ)]
  ring

theorem mesh_det (s : ℝ) (q : ℕ → ℝ) (m : ℕ) :
    V (orderTest s q) (mesh s (m+1)) =
      (∏ i ∈ Finset.range m, increment (q i)) *
        (powers (fun i => baseExp (q i)) m).det := by
  let A := (mat (orderTest s q) (mesh s (m+1)))ᵀ
  let B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of fun i =>
    Fin.cons (A i 0) (fun j : Fin m => A i j.succ - A i j.castSucc)
  have hd : A.det = B.det := by
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1)
    · intro i; simp [B]
    intro i j; simp [B]
  have hz (j : Fin (m+1)) (hj : j ≠ 0) : B 0 j = 0 := by
    obtain ⟨j,rfl⟩ := j.eq_succ_of_ne_zero hj
    simp [B,A,mat,orderTest]
  have he : B.submatrix Fin.succ Fin.succ =
      Matrix.of (fun i j : Fin m => increment (q i.val) * powers
        (fun l => baseExp (q l)) m i j) := by
    ext i j
    simp only [B,A,Matrix.submatrix_apply,Matrix.of_apply,Fin.cons_succ,
      Matrix.transpose_apply,mat,Fin.val_succ,Fin.coe_castSucc,mesh,orderTest,Nat.cast_add,
      Nat.cast_one,BP.time_T,powers]
    simpa only [wave] using sub_eq_of_eq_add (wave_step (q i.val) j.val)
  rw [V,← Matrix.det_transpose]
  change A.det = _
  rw [hd,Matrix.det_succ_row_zero,Finset.sum_eq_single 0 _ (by simp),Fin.succAbove_zero,he,
    Matrix.det_mul_column,show B 0 0 = 1 by simp [B,A,mat,orderTest],Fin.val_zero,pow_zero,
    one_mul,one_mul,← Fin.prod_univ_eq_prod_range]
  intro j _ hj
  rw [hz _ hj,mul_zero,zero_mul]

theorem mesh_next (s : ℝ) (q : ℕ → ℝ) (k : ℕ) :
    V (orderTest s q) (mesh s (k+1+1)) =
      V (orderTest s q) (mesh s (k+1)) * (increment (q k) *
        ∏ i ∈ Finset.range k, (baseExp (q k)-baseExp (q i))) := by
  rw [mesh_det,mesh_det,Finset.prod_range_succ,powers_next]
  ring

end Planar.MT
