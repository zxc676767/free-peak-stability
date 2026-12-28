import MSDet
import MTIntegral

/-! Cofactor expansion and exact integration against a moment difference. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I J : Set ℝ} {R S D w : ℝ → ℝ} {η : ℕ → ℝ → ℝ}
  {m n j k : ℕ} {x y z : ℝ} {b d : Bool}

variable {u : Fin m → ℝ}

def cof (η : ℕ → ℝ → ℝ) (u : Fin m → ℝ) (i : Fin (m+1)) :=
  (-1:ℝ)^(m+i.val) * (Matrix.of fun p q : Fin m => η (i.succAbove q).val (u p)).det

theorem cof_last (η : ℕ → ℝ → ℝ) (u : Fin m → ℝ) :
    cof η u (Fin.last m) = V η u := by
  simp only [cof,Fin.val_last,Fin.succAbove_last,← two_mul,pow_mul]
  norm_num [V,mat]

theorem V_push (η : ℕ → ℝ → ℝ) (u : Fin m → ℝ) (x : ℝ) :
    V η (push u x) = combo η (cof η u) x := by
  rw [V,Matrix.det_succ_row _ (Fin.last _),combo]
  apply Finset.sum_congr rfl
  intro i _
  have he : ((mat η (push u x)).submatrix (Fin.last m).succAbove i.succAbove) =
      Matrix.of (fun p q : Fin m => η (i.succAbove q).val (u p)) := by
    ext
    simp [mat]
  rw [he,cof,Fin.val_last]
  simp only [mat,Matrix.of_apply,push_last]
  ring

def test (η : ℕ → ℝ → ℝ) (u : Fin m → ℝ) (n : ℕ) (w R S : ℝ → ℝ) (t : ℝ) :=
  V η (push u t) * (R t ^ n - S t ^ n) * w t

theorem test_cont (h : System I n w η k) (hm : m ≤ k)
    (hr : Adm I R) (hs : Adm I S) (u : Fin m → ℝ) :
    ContinuousOn (test η u n w R S) I := by
  unfold test
  simp only [V_push,combo]
  apply ContinuousOn.mul _ h.wc
  apply ContinuousOn.mul _ (((hr.cont h.dom).pow n).sub ((hs.cont h.dom).pow n))
  apply continuousOn_finset_sum
  intro i _
  exact continuousOn_const.mul (h.cont _ (by omega))

theorem test_int (h : System I n w η k) (hm : m ≤ k)
    (hr : Adm I R) (hs : Adm I S) (u : Fin m → ℝ)
    (he : ∀ i < k, mom I n w (η i) R = mom I n w (η i) S) :
    IntegrableOn (test η u n w R S) I ∧
    (∫ t in I, test η u n w R S t) =
      V η u * (mom I n w (η m) R - mom I n w (η m) S) := by
  let f := fun (i : Fin (m+1)) (t : ℝ) =>
    cof η u i * (η i.val t * R t ^ n * w t - η i.val t * S t ^ n * w t)
  have hi (i : Fin (m+1)) : Integrable (f i) (volume.restrict I) :=
    ((h.mom_int (i:=i.val) (by omega) hr).sub
      (h.mom_int (i:=i.val) (by omega) hs)).const_mul _
  have hq : test η u n w R S = fun t => ∑ i, f i t := by
    funext t
    rw [test,V_push,combo,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f]
    ring
  rw [hq]
  refine ⟨integrable_finset_sum _ (fun i _ => hi i),?_⟩
  have hj (i : Fin (m+1)) :
      (∫ t in I, f i t) = cof η u i * (mom I n w (η i.val) R - mom I n w (η i.val) S) := by
    dsimp only [f]
    rw [integral_const_mul,integral_sub (h.mom_int (i:=i.val) (by omega) hr)
        (h.mom_int (i:=i.val) (by omega) hs)]
    rfl
  rw [integral_finset_sum _ (fun i _ => hi i),Finset.sum_eq_single (Fin.last m),
    hj,cof_last,Fin.val_last]
  · intro i _ hne
    have hl : i.val < k := lt_of_lt_of_le (show i < Fin.last m from
      lt_of_le_of_ne (Fin.le_last i) hne) hm
    rw [hj,he i.val hl,sub_self,mul_zero]
  simp

end Planar.MT
