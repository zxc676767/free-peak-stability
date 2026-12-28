import LPLocal
import LPPortion

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

namespace Chain
variable (D : Chain μ) {Z : ℝ → E}

def prim (A : Set E) (Y : E →ₗ[ℝ] ℝ) (X : ℝ → E) (p : ℝ) :=
  D.y p * (X p).1 + D.tail (D.density A Y) p

theorem piece_estimate (P : KL.Face A Y) (h : Exposed A Y X)
    (hx : ∀ p, (Z p).1=D.x p) (hy : ∀ p, Y (Z p)=D.y p)
    (n i : ℕ) (hn : 0<n) :
    let p := slope n i
    let q := slope n (i+1)
    piece Y (X+Z) n i - piece Y X n i - piece Y Z n i -
      (D.prim A Y X q - D.prim A Y X p) ∈
        Icc (0:ℝ) ((n:ℝ)⁻¹*(P.r-P.l)*(D.x q-D.x p)) := by
  intro p q
  have he : p-q=(n:ℝ)⁻¹ := mesh n i
  have hp : q<p := sub_pos.mp (by rw [he]; positivity)
  have hi := D.int (A:=A) ⟨P.compact,P.convex,P.nonempty⟩ Y
  let a := roof A Y p + p*(X q).1
  let b := (X q).1
  have ht : Integrable (fun ω => a*D.m ω-b*(D.τ ω*D.m ω)-D.density A Y ω) μ :=
    ((D.mass.const_mul a).sub (D.moment.const_mul b)).sub hi
  have hl := D.part ht hp (cost P h D hp)
  rw [D.lin hi,D.lin hi,he] at hl
  unfold a b at hl
  rw [roof_eq h] at hl
  simp only [piece,Pi.add_apply,map_add,Prod.fst_add,hx,hy,prim]
  rw [cross_quad]
  exact hl

theorem estimate (P : KL.Face A Y) (h : Exposed A Y X)
    (hx : ∀ p, (Z p).1=D.x p) (hy : ∀ p, Y (Z p)=D.y p)
    (n : ℕ) (hn : 0<n) :
    approxArea Y (X+Z) n - approxArea Y X n - approxArea Y Z n -
      (D.prim A Y X (-(n:ℝ)) - D.prim A Y X n) ∈
        Icc (0:ℝ) ((n:ℝ)⁻¹*(P.r-P.l)*D.width) := by
  let g := fun i => D.prim A Y X (slope n i)
  let l := fun i => D.x (slope n i)
  have he : D.prim A Y X (-(n:ℝ)) - D.prim A Y X n =
      ∑ i ∈ Finset.range (steps n), (g (i+1)-g i) := by
    rw [Finset.sum_range_sub]
    simp only [g,slope_start,slope_last n hn]
  rw [he]
  simp only [approxArea,← Finset.sum_sub_distrib]
  have h₁ := fun i => D.piece_estimate P h hx hy n i hn
  refine ⟨Finset.sum_nonneg (fun i _ => (h₁ i).1),?_⟩
  refine (Finset.sum_le_sum (fun i _ => (h₁ i).2)).trans ?_
  rw [← Finset.mul_sum]
  change (n:ℝ)⁻¹*(P.r-P.l)*(∑ i ∈ Finset.range (steps n), (l (i+1)-l i)) ≤ _
  rw [Finset.sum_range_sub]
  exact mul_le_mul_of_nonneg_left
    (sub_le_self _ (D.x_range _).1 |>.trans (D.x_range _).2)
    (mul_nonneg (by positivity) (sub_nonneg.mpr P.lr))
end Chain

end Planar.LP
