import MTBase

/-! Generalized Vandermonde determinants. The complete Chebyshev
hypothesis gives nonsingularity for each initial segment. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I J : Set ℝ} {R S D w : ℝ → ℝ} {η : ℕ → ℝ → ℝ}
  {m n j k : ℕ} {x y z : ℝ} {b d : Bool}

def mat (η : ℕ → ℝ → ℝ) (u : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of (fun i j => η j.val (u i))

def V (η : ℕ → ℝ → ℝ) (u : Fin m → ℝ) := (mat η u).det

def push (u : Fin m → ℝ) (x : ℝ) : Fin (m+1) → ℝ := Fin.snoc u x

variable {u v : Fin m → ℝ}

@[simp] theorem push_last (u : Fin m → ℝ) (x : ℝ) : push u x (Fin.last _) = x :=
  Fin.snoc_last _ _
@[simp] theorem push_cast (u : Fin m → ℝ) (x : ℝ) (i : Fin m) :
    push u x i.castSucc = u i := Fin.snoc_castSucc _ _ _

theorem push_mem (hu : ∀ i, u i ∈ I) (hx : x ∈ I) : ∀ i, push u x i ∈ I := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa using hx
  | cast i => simpa using hu i

theorem push_strict (hu : StrictMono u) (hx : ∀ i, u i < x) : StrictMono (push u x) := by
  intro i j hij
  cases i using Fin.lastCases with
  | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
  | cast i =>
    cases j using Fin.lastCases with
    | last => simpa using hx i
    | cast j => simpa using hu (show i < j from hij)

theorem push_inj (hu : Function.Injective u) (hx : ∀ i, u i ≠ x) :
    Function.Injective (push u x) := by
  intro i j h
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · rfl
  · rename_i i; simp at h; exact (hx i h.symm).elim
  · rename_i i; simp at h; exact (hx i h).elim
  simp only [push_cast] at h
  exact congrArg Fin.castSucc (hu h)

theorem V_ne (h : System I n w η k) (hm : m ≤ k+1)
    (hu : ∀ i, u i ∈ I) (hi : Function.Injective u) : V η u ≠ 0 := by
  cases m with
  | zero => simp [V]
  | succ m =>
    rw [V,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit]
    intro a b hab
    by_contra he
    have ht := h.cheb m (by omega) (a-b) (sub_ne_zero.mpr he)
    have hz : (mat η u).mulVec (a-b) = 0 := by rw [Matrix.mulVec_sub,hab,sub_self]
    have he' := ht (Finset.univ.image u) (by
      intro t h'
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h'
      refine ⟨hu i,?_⟩
      simpa only [Matrix.mulVec,dotProduct,mat,Matrix.of_apply,Pi.zero_apply,combo,
        mul_comm] using congrFun hz i)
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at he'
    omega

theorem V_cont (h : System I n w η k) (hm : m ≤ k+1)
    {A : Set (Fin m → ℝ)} (ha : ∀ t ∈ A, ∀ i, t i ∈ I) :
    ContinuousOn (V η) A := by
  unfold V
  simp_rw [Matrix.det_apply]
  apply continuousOn_finset_sum
  intro σ _
  apply ContinuousOn.const_smul
  apply continuousOn_finset_prod
  intro i _
  exact (h.cont i.val (by omega)).comp (continuous_apply (σ i)).continuousOn
    (fun t ht => ha t ht _)

theorem V_swap (u : Fin m → ℝ) {i j : Fin m} (h : i ≠ j) :
    V η (u ∘ Equiv.swap i j) = - V η u := by
  change ((mat η u).submatrix (Equiv.swap i j) id).det = - (mat η u).det
  rw [Matrix.det_permute,Equiv.Perm.sign_swap h]
  simp

end Planar.MT
