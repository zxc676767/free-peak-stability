import LPMixed

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

def slide (a : ℝ) (Z : ℝ → E) (p : ℝ) := Z p - (a,0)

theorem slide_area (a : ℝ) (Z : ℝ → E) (hY : Y (a,0) = 0) (n : ℕ) :
    approxArea Y (slide a Z) n = approxArea Y Z n := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [piece,quad,slide,Prod.fst_sub,map_sub,hY,sub_zero,sub_sub_sub_cancel_right]

theorem slide_cross {Z : ℝ → E} (D : Chain μ) (hA : Body A)
    (h : Exposed A Y X) (a : ℝ) (hY : Y (a,0) = 0)
    (hx : ∀ p, (Z p).1-a=D.x p) (hy : ∀ p, Y (Z p)=D.y p) :
    Tendsto (fun n => approxArea Y (X+Z) n - approxArea Y X n - approxArea Y Z n)
      atTop (𝓝 (payment D A Y)) := by
  have he : X + slide a Z = slide a (X+Z) := by
    funext p
    simp only [slide,Pi.add_apply,add_sub_assoc]
  have h' : ∀ p, Y (slide a Z p)=D.y p := by
    simp only [slide,map_sub,hY,sub_zero,hy,implies_true]
  refine (D.payment_limit hA h (Z:=slide a Z) hx h').congr' (Eventually.of_forall ?_)
  intro n
  rw [he,slide_area a _ hY,slide_area a _ hY]

end Planar.LP
