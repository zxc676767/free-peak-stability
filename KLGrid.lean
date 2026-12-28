import KLLine

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KL
open KG
variable {A B : Set E} {Y : E →ₗ[ℝ] ℝ} {x y z a b p q t : ℝ} {X : ℝ → E}

def slope (n i : ℕ) : ℝ := (n:ℝ)-(i:ℝ)*(n:ℝ)⁻¹

def steps (n : ℕ) := 2*n^2

def piece (Y : E →ₗ[ℝ] ℝ) (X : ℝ → E) (n i : ℕ) :=
  quad (X (slope n i)).1 (Y (X (slope n i))) (slope n i) (X (slope n (i+1))).1

def approxArea (Y : E →ₗ[ℝ] ℝ) (X : ℝ → E) (n : ℕ) :=
  ∑ i∈Finset.range (steps n), piece Y X n i

theorem mesh (n i : ℕ) : slope n i-slope n (i+1)=(n:ℝ)⁻¹ := by
  rw [slope,slope,Nat.cast_succ]
  ring

theorem slope_start (n : ℕ) : slope n 0 = (n:ℝ) := by simp [slope]

theorem slope_last (n : ℕ) (hn : 0<n) : slope n (steps n) = -(n:ℝ) := by
  unfold slope steps
  push_cast
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  field_simp
  ring

theorem area_middle (P : Face A Y) (h : Exposed A Y X) (n : ℕ) (hn : 0<n) :
    let m := ∫ x in (X n).1..(X (-(n:ℝ))).1, P.F x
    0 ≤ approxArea Y X n-m ∧
    approxArea Y X n-m ≤ (n:ℝ)⁻¹*(P.r-P.l)^2 := by
  intro m
  let f := fun i => (X (slope n i)).1
  let g := fun i => ∫ x in f i..f (i+1), P.F x
  let I := Finset.range (steps n)
  have hs (i : ℕ) : f i ∈ Icc P.l P.r := P.support _ (h _).1
  have ht : ∑ i∈I, g i=m := by
    have he := intervalIntegral.sum_integral_adjacent_intervals
      (a:=f) (n:=steps n) (fun i _ => P.int (hs i) (hs (i+1)))
    change (∑ i∈I, g i) = _
    simpa only [m,g,I,f,slope_start,slope_last n hn] using he
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  have hl (i : ℕ) : 0 ≤ piece Y X n i-g i ∧
      piece Y X n i-g i ≤ (n:ℝ)⁻¹*(P.r-P.l)*(f (i+1)-f i) := by
    have hv : slope n (i+1)<slope n i :=
      sub_pos.mp ((mesh n i).symm ▸ inv_pos.mpr hp)
    rw [← mesh n i]
    exact local_area P h hv
  rw [← ht,approxArea,← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg (fun i _ => (hl i).1),?_⟩
  refine (Finset.sum_le_sum (fun i _ => (hl i).2)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_range_sub,pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (hs _).2 (hs _).1)
    (mul_nonneg (inv_pos.mpr hp).le (sub_nonneg.mpr P.lr))

end Planar.KL
