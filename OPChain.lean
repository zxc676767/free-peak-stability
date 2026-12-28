import OPBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}


def line (x y : Space n) (t : ℝ) := x+t • (y-x)
def grid (x y : Space n) (N k : ℕ) := line x y (k/(N:ℝ))
def speed (A : Set (Space n)) (δ : ℝ) (P : Space n → Dual n) (x : Space n) :=
  (supVal A (P x) - 1) / δ

theorem grid_sub (x y : Space n) (N k : ℕ) :
    grid x y N (k+1) - grid x y N k = (N:ℝ)⁻¹ • (y-x) := by
  rw [grid,grid,line,line,add_sub_add_left_eq_sub,← sub_smul,Nat.cast_add,
    Nat.cast_one,add_div,add_sub_cancel_left,one_div]

theorem sum_osc (x y : Space n) (P : Space n → Dual n) {N : ℕ} (hN : 0<N) :
    (∑ k ∈ Finset.range N, osc (P (grid x y N k)) (P (grid x y N (k+1)))
      (grid x y N k) (grid x y N (k+1))) = (N:ℝ)⁻¹ * osc (P x) (P y) x y := by
  let g := fun k => P (grid x y N k) (y-x)
  have he (k) : osc (P (grid x y N k)) (P (grid x y N (k+1)))
      (grid x y N k) (grid x y N (k+1)) = (N:ℝ)⁻¹ * (g (k+1) - g k) := by
    rw [osc,grid_sub,map_smul,smul_eq_mul,ContinuousLinearMap.sub_apply]
  simp_rw [he]
  rw [← Finset.mul_sum,Finset.sum_range_sub]
  simp [g,grid,line,div_self (show (N:ℝ)≠0 by positivity),osc]

/-- Along a uniform chain, the directional oscillations telescope with a
factor 1/N. There is no derivative of the normal map in this bound. -/
theorem chain (h : Pair A B C) {P : Space n → Dual n} (hδ : 0<δ)
    {N : ℕ} (hN : 0<N)
    (ha : ∀ k≤N, reach A (grid x y N k) ≤ L)
    (hb : ∀ k≤N, reach B (grid x y N k) ≤ L)
    (hp : ∀ k≤N, Touch C (grid x y N k) (P (grid x y N k))) :
    |speed A δ P y-speed A δ P x| ≤
      ((∑ k ∈ Finset.range N, loss A B C (grid x y N (k+1))) +
        L*((N:ℝ)⁻¹ * osc (P x) (P y) x y))/δ := by
  let g := grid x y N
  let w := fun i => supVal A (P (g i))
  have hh := Finset.sum_le_sum (s:=Finset.range N)
    (fun k hk => step h (hp k (Finset.mem_range.mp hk).le)
      (hp (k+1) (Finset.mem_range.mp hk))
      (ha _ (Finset.mem_range.mp hk)) (hb _ (Finset.mem_range.mp hk)))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_osc x y P hN] at hh
  have he := (Finset.abs_sum_le_sum_abs (fun k => w (k+1)-w k) (Finset.range N)).trans hh
  rw [Finset.sum_range_sub] at he
  have h₀ : w 0 = supVal A (P x) := by simp [w,g,grid,line]
  have h₁ : w N = supVal A (P y) := by
    simp [w,g,grid,line,div_self (show (N:ℝ)≠0 by positivity)]
  rw [h₀,h₁] at he
  rw [speed,speed,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hδ]
  exact div_le_div_of_nonneg_right he hδ.le

end Planar.OP
