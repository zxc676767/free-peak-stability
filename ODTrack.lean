import ODSegment
import ODMoving
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}
open JS LP OA
variable {X Y : ℕ → Set (Space 2)} {U : Dual 2 → ℝ} {u : ℕ → Space 2}
  {r : ℕ → ℝ} {t : ℝ} {z : Space 2}

def read (X Y : ℕ → Set (Space 2)) (u : ℕ → Space 2) (δ r : ℕ → ℝ) (j : ℕ) (p : Dual 2) :=
  (2*r j-1)*pairChange (X j) (Y j) (u j) (δ j) p

theorem follows (ht : Tracks X Y u δ id U) (hr : Tendsto r atTop (𝓝 t)) :
    MovesTo (read X Y u δ r) (fun p => (2*t-1)*U p) := by
  intro l hl x y hx
  exact (((hr.comp hl.tendsto_atTop).const_mul 2).sub_const 1).mul (ht l hl x y hx)

theorem controls (hu : Continuous U) (ht : Tracks X Y u δ id U)
    (hr : ∀ j, r j∈Icc (0:ℝ) 1) : BoundedOnCompacts (read X Y u δ r) := by
  intro S hs
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn hu.continuousOn
  refine ⟨|D|+1,by positivity,?_⟩
  filter_upwards [ht.uniform hu _ hs 1 zero_lt_one] with j hj
  intro p hp
  rw [read,abs_mul]
  have hb : |2*r j-1|≤1 := abs_le.mpr (by constructor <;> linarith only [(hr j).1,(hr j).2])
  apply (mul_le_of_le_one_left (abs_nonneg _) hb).trans
  have hh := hD p hp
  rw [Real.norm_eq_abs] at hh
  have hx := hj p hp
  simp only [id_eq] at hx
  linarith only [hh,hx,le_abs_self D,abs_sub_abs_le_abs_sub
    (pairChange (X j) (Y j) (u j) (δ j) p) (U p)]

end Planar.OD
