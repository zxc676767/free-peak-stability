import KLLimit

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KL
open KG
variable {A B : Set E} {Y : E →ₗ[ℝ] ℝ} {x y z a b p q t : ℝ} {X : ℝ → E}

variable {Z W : ℝ → E}

theorem Exposed.add (hx : Exposed A Y X) (hz : Exposed B Y Z) :
    Exposed (A+B) Y (X+Z) := by
  intro p
  refine ⟨⟨X p,(hx p).1,Z p,(hz p).1,rfl⟩,?_⟩
  rintro _ ⟨u,hu,v,hv,rfl⟩
  simp only [Pi.add_apply,map_add,Prod.fst_add]
  linarith only [(hx p).2 u hu,(hz p).2 v hv]

theorem Exposed.smul (hx : Exposed A Y X) (ha : 0≤a) :
    Exposed (a • A) Y (a • X) := by
  intro p
  refine ⟨⟨X p,(hx p).1,rfl⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  simp only [Pi.smul_apply,map_smul,Prod.smul_fst,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left ((hx p).2 u hu) ha]

theorem bilinear_grid (Y : E →ₗ[ℝ] ℝ) (X Z : ℝ → E) (a b : ℝ) (n : ℕ) :
    approxArea Y (a • X+b • Z) n =
      a^2 * approxArea Y X n+b^2 * approxArea Y Z n+
        a*b * (approxArea Y (X+Z) n-approxArea Y X n-approxArea Y Z n) := by
  unfold approxArea
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [piece,quad,Pi.smul_apply,Pi.add_apply,map_add,map_smul,
    Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  ring

theorem triple_grid (Y : E →ₗ[ℝ] ℝ) (X Z W : ℝ → E) (n : ℕ) :
    approxArea Y (X+Z+W) n + approxArea Y X n + approxArea Y Z n + approxArea Y W n =
      approxArea Y (X+Z) n + approxArea Y (X+W) n + approxArea Y (Z+W) n := by
  unfold approxArea
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [piece,quad,Pi.add_apply,map_add,Prod.fst_add]
  ring

end Planar.KL
