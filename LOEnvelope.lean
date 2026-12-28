import LOGraph
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical RealInnerProductSpace
namespace Planar.LO
open Dimension
variable {n : ℕ} {A B : Set (Space n)} {f g : Space n → ℝ}
  {x y z p q : Space n} {a b t : ℝ}
variable {u v : Space n} {X Y : Space n → Space n}


theorem Graph.optimal (h : Graph A f X Y) (p : Space n) (hz : z∈A) :
    penalty f p (X p) ≤ penalty f p z := by
  have h1 := (h.supp p).2 _ hz
  rw [show Y p=(2:ℝ) • p-X p by rw [← h.eq]; abel] at h1
  have h2 := real_inner_self_nonneg (x:=z-X p)
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_right] at h1 h2
  rw [real_inner_comm z (X p)] at h2
  unfold penalty
  linarith only [h1,h2]

def envelope (f : Space n → ℝ) (X : Space n → Space n) (p : Space n) :=
  -penalty f p (X p)/2

theorem Graph.slope (h : Graph A f X Y) (p q : Space n) :
    ⟪X p,q-p⟫ ≤ envelope f X q - envelope f X p := by
  have hh := h.optimal q (h.supp p).1
  unfold envelope
  unfold penalty at hh ⊢
  rw [inner_sub_right]
  linarith only [hh]

theorem Graph.remainder (h : Graph A f X Y) (p u : Space n) :
    ‖envelope f X (p+u)-envelope f X p-⟪X p,u⟫‖ ≤ 2*‖u‖^2 := by
  have hl := h.slope p (p+u)
  have hr := h.slope (p+u) p
  rw [add_sub_cancel_left] at hl
  rw [show p-(p+u) = -u by abel,inner_neg_right] at hr
  have he := (le_abs_self _).trans ((abs_real_inner_le_norm (X (p+u)-X p) u).trans
    (mul_le_mul_of_nonneg_right (h.dist (p+u) p).1 (norm_nonneg _)))
  rw [add_sub_cancel_left,inner_sub_left] at he
  rw [Real.norm_of_nonneg (by linarith only [hl] :
    0≤envelope f X (p+u)-envelope f X p-⟪X p,u⟫)]
  linarith only [hr,he]

end Planar.LO
