import KDUnit

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KD


variable {x y z a b t u v r p q : ℝ} {W F G H D : ℝ → ℝ}
open KG KA
variable {A B : Set E}
variable (S : KG.Profile A) (T : KG.Profile B) (R : KG.Profile (middle A B))

theorem abc (x y : ℝ) :
    R.left+R.width*((1-theta S T)*x+theta S T*y) =
    1/2*(S.left+S.width*x)+(1-1/2)*(T.left+T.width*y) := by
  rw [(mix_width S T R).1,(mix_width S T R).2,theta_sub]
  unfold theta
  have hd := add_pos S.pos T.pos
  field_simp
  ring

theorem align (x y : ℝ) :
    (1-theta S T)*(S.width*x)+theta S T*(crossScale S T*y) =
    midScale S T*(1/2*x+(1-1/2)*y) := by
  rw [theta_sub]
  unfold crossScale dilation theta midScale
  have hd := add_pos S.pos T.pos
  have ht := T.pos
  field_simp
  ring

theorem profile_above :
    Covers (theta S T) (upper S S.width) (upper T (crossScale S T)) (upper R (midScale S T)) := by
  intro x hx y hy
  have hg := mid_mem (S.top hx) (T.top hy)
  change (1/2*(S.left+S.width*x)+(1-1/2)*(T.left+T.width*y),
    1/2*S.hi x+(1-1/2)*T.hi y) ∈ middle A B at hg
  rw [← abc S T R x y] at hg
  unfold upper
  rw [align]
  exact mul_le_mul_of_nonneg_left
    (((R.slice _ (mix_mem (theta_mem S T) hx hy) _).mp hg).2) (mid_pos S T).le

theorem profile_below :
    Covers (theta S T) (lower S S.width) (lower T (crossScale S T)) (lower R (midScale S T)) := by
  intro x hx y hy
  have hg := mid_mem (S.bottom hx) (T.bottom hy)
  change (1/2*(S.left+S.width*x)+(1-1/2)*(T.left+T.width*y),
    1/2*(-S.lo x)+(1-1/2)*(-T.lo y)) ∈ middle A B at hg
  rw [← abc S T R x y] at hg
  unfold lower
  rw [align]
  apply mul_le_mul_of_nonneg_left _ (mid_pos S T).le
  linarith only [((R.slice _ (mix_mem (theta_mem S T) hx hy) _).mp hg).1]
end Planar.KD
