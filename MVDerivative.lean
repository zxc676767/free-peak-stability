import MVPolynomial

/-! Exact derivative with no interchange of a limit and an integral. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.MT.Var
variable {I : Set ℝ} {R W d : ℝ → ℝ} {n : ℕ}
variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def delta (I : Set ℝ) (n : ℕ) (W R d : ℝ → ℝ) :=
  (n : ℝ) * ∫ t in I, (W t * d t) * R t ^ (n-1)

theorem delta_step :
    delta I n (fun t => W t * R t) R d + (∫ t in I, (W t * d t) * R t ^ n) =
      delta I (n+1) W R d := by
  simp only [delta,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  congr 1
  cases n with
  | zero => simp
  | succ n =>
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    rw [Nat.add_sub_cancel,pow_succ]
    ring

theorem poly_deriv (hd : Dom I) (h : Weight I n W) (hr : LinearGrowth I R)
    {D : ι → ℝ → ℝ} (hs : ∀ j, LinearGrowth I (D j)) (l : ι → E →L[ℝ] ℝ) :
    HasStrictFDerivAt (poly I n W R D l) (∑ j, delta I n W R (D j) • l j) 0 := by
  induction n generalizing W with
  | zero =>
    simp only [poly,pow_zero,delta,Nat.cast_zero,zero_mul,zero_smul,Finset.sum_const_zero]
    exact hasStrictFDerivAt_const (𝕜:=ℝ) (∫ t in I, W t * 1) (0:E)
  | succ n ih =>
    rw [recurrence hd h hr hs]
    have hs' := HasStrictFDerivAt.sum (u:=Finset.univ)
      (fun j _ => (l j).hasStrictFDerivAt.mul (ih (h.drop hd (hs j))))
    have hh := (ih (h.drop hd hr)).add hs'
    simp only [map_zero,zero_smul,zero_add,← Finset.sum_add_distrib,← add_smul] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [poly,path_zero,delta_step]

end Planar.MT.Var
