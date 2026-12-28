import MVDual
import MVRay

/-! A finite positive spanning family with a built-in right inverse. The
columns are the coordinate vectors together with minus their sum. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.MT.Var

abbrev Index (k : ℕ) := Option (Fin (k+1))
abbrev Param (k : ℕ) := ℝ × Coord k

variable {I : Set ℝ} {R w : ℝ → ℝ} {n k : ℕ} {η : ℕ → ℝ → ℝ}
variable {S : Index k → ℝ → ℝ} {a : Index k → ℝ}

def column : Index k → Coord k
  | none => fun _ => -1
  | some i => unitVec i

def coord : Index k → Param k →L[ℝ] ℝ
  | none => ContinuousLinearMap.fst ℝ ℝ (Coord k)
  | some i => ContinuousLinearMap.fst ℝ ℝ (Coord k) +
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Coord k))

def coeff (a : Index k → ℝ) (j : Index k) := a j • coord j

structure Frame (I : Set ℝ) (n : ℕ) (w : ℝ → ℝ) (η : ℕ → ℝ → ℝ) (k : ℕ)
    (R : ℝ → ℝ) (S : Index k → ℝ → ℝ) (a : Index k → ℝ) : Prop where
  adm : ∀ j, Adm I (S j)
  strict : ∀ j, StrictConcaveOn ℝ I (S j)
  pos : ∀ j, 0 < a j
  eq : ∀ j, a j • first I n w η k R (fun t => S j t - R t) = column j

theorem frame_exists (h : System I n w η k) (hr : Adm I R)
    (hc : 0 ∈ interior (C I n w η k R)) :
    ∃ S a, Frame I n w η k R S a := by
  choose S a hS hS' ha he using fun j : Index k => ray h hr hc (column j)
  exact ⟨S,a,hS,hS',ha,he⟩

theorem Frame.coeff_pos (hf : Frame I n w η k R S a) (j : Index k) :
    0 < coeff a j (1,0) := by
  cases j <;> simp [coeff,coord,hf.pos]

theorem Frame.projection (hf : Frame I n w η k R S a) (i : Fin (k+1)) :
    (∑ j, first I n w η k R (fun t => S j t - R t) i • coeff a j) =
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Coord k)) := by
  have he (j) : first I n w η k R (fun t => S j t - R t) i • coeff a j =
      column j i • coord j := by
    rw [coeff,smul_smul,mul_comm,← hf.eq j,Pi.smul_apply,smul_eq_mul]
  simp only [he,Fintype.sum_option,column,unitVec,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,coord]
  apply ContinuousLinearMap.ext
  intro x
  simp

end Planar.MT.Var
