import MVWeights
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! A finite-dimensional moment is polynomial in the perturbation
parameters. We use the recurrence obtained by peeling off one factor
of the profile. Finite sums can be integrated even for signed parameters. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.MT.Var
variable {I : Set ℝ} {R W : ℝ → ℝ} {n : ℕ}
variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def path (R : ℝ → ℝ) (d : ι → ℝ → ℝ) (l : ι → E →L[ℝ] ℝ) (x : E) (t : ℝ) :=
  R t + ∑ j, l j x * d j t

def poly (I : Set ℝ) (n : ℕ) (W R : ℝ → ℝ) (d : ι → ℝ → ℝ)
    (l : ι → E →L[ℝ] ℝ) (x : E) :=
  ∫ t in I, W t * path R d l x t ^ n

variable {d : ι → ℝ → ℝ} {l : ι → E →L[ℝ] ℝ}

theorem path_zero : path R d l 0 = R := by
  ext t
  simp [path]

theorem expand (n : ℕ) (W R : ℝ → ℝ) (x : E) :
    (fun t => W t * path R d l x t ^ (n+1)) =
      fun t => (W t * R t) * path R d l x t ^ n +
        ∑ j, l j x * ((W t * d j t) * path R d l x t ^ n) := by
  ext t
  rw [pow_succ]
  generalize path R d l x t ^ n = a
  simp only [path,mul_add,Finset.mul_sum]
  congr 1
  · ring
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem path_int (hd : Dom I) (h : Weight I n W) (hr : LinearGrowth I R)
    (hs : ∀ j, LinearGrowth I (d j)) (l : ι → E →L[ℝ] ℝ) (x : E) :
    IntegrableOn (fun t => W t * path R d l x t ^ n) I := by
  induction n generalizing W with
  | zero => simpa only [pow_zero] using h.int
  | succ n ih =>
    rw [expand]
    exact (ih (h.drop hd hr)).integrable.add
      (integrable_finset_sum _ (fun j _ => (ih (h.drop hd (hs j))).integrable.const_mul _))

theorem recurrence (hd : Dom I) (h : Weight I (n+1) W) (hr : LinearGrowth I R)
    (hs : ∀ j, LinearGrowth I (d j)) (l : ι → E →L[ℝ] ℝ) :
    poly I (n+1) W R d l = fun x => poly I n (fun t => W t*R t) R d l x +
      ∑ j, l j x * poly I n (fun t => W t*d j t) R d l x := by
  funext x
  have hi (j : ι) (_ : j ∈ Finset.univ) :=
    (path_int hd (h.drop hd (hs j)) hr hs l x).integrable.const_mul (l j x)
  unfold poly
  rw [expand n W R x,integral_add (path_int hd (h.drop hd hr) hr hs l x)
    (integrable_finset_sum _ hi),integral_finset_sum _ hi]
  simp only [integral_const_mul]

end Planar.MT.Var
