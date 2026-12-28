import JSMeanBudget

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


/-- The three raw moments of a flat model are polynomials in its offset.
Here the offset ranges over all reals. -/
theorem smooth_moment (hs : 0<1+(n:ℝ)*s) {i : ℕ} (hi : i≤2) :
    ContDiffAt ℝ 1 (fun c => moment n (BP.high s c) i) 0 := by
  have hp : (fun c => moment n (BP.high s c) i) =
      fun c => ∑ j ∈ Finset.range (n+1),
        c^(n-j)*(n.choose j:ℝ)*moment j (T s) i := by
    funext c
    let g (j : ℕ) (y : ℝ) :=
      c^(n-j)*(n.choose j:ℝ)*(Real.exp (-y)*T s y^j*y^i)
    have hg (j : ℕ) (hj : j ∈ Finset.range (n+1)) : IntegrableOn (g j) (Ioi 0) :=
      (ref_int (smaller hs (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) hi).const_mul _
    have he : (fun y => Real.exp (-y)*BP.high s c y^n*y^i) =
        fun y => ∑ j ∈ Finset.range (n+1),g j y := by
      funext y
      rw [BP.high,add_pow,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      unfold g
      ring
    rw [moment,he,integral_finset_sum _ hg]
    simp only [g,integral_const_mul,moment]
  rw [hp]
  apply ContDiffAt.sum
  intro j _
  exact ((contDiffAt_id.pow (n-j)).mul contDiffAt_const).mul contDiffAt_const

theorem smooth_pair (hs : 0<1+(n:ℝ)*s) :
    ContDiffAt ℝ 1 (V.loss n s) 0 ∧ ContDiffAt ℝ 1 (V.gap n s) 0 := by
  have hm := smooth_moment hs (show 0≤2 by decide)
  have hm' : moment n (BP.high s 0) 0 ≠ 0 := (mass_pos (high_arc s le_rfl) hs).ne'
  have ha : ContDiffAt ℝ 1 (fun c => avg n (BP.high s c)) 0 :=
    ((smooth_moment hs (show 1≤2 by decide)).div hm hm').sub contDiffAt_const
  exact ⟨contDiffAt_const.sub ha,contDiffAt_const.sub
    ((((smooth_moment hs le_rfl).div hm hm').sub ((ha.add contDiffAt_const).pow 2)).sub
      contDiffAt_const)⟩

end Planar.JS
