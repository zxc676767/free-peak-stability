import BEMBilinear
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEM
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}


def cross (K X Y : Set (Space (m+2))) :=
  lin K X*lin K Y/(((m+2:ℕ):ℝ)*volume.real K)^2 -
  mixed K X Y/(((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)*volume.real K)

theorem flip (K X Y : Set (Space (m+2))) : cross K X Y=cross K Y X := by
  rw [cross,cross,symm,mul_comm (lin K X)]

theorem cross_add (hk : PR.Solid K) (hx : PR.Solid X) (hy : PR.Solid Y)
    (hz : PR.Solid Z) :
    cross K X (Y+Z)=cross K X Y+cross K X Z := by
  rw [cross,cross,cross,add hk hy hz,mixed_add hk hx hy hz]
  ring

theorem cross_scale (hk : PR.Solid K) (hx : PR.Solid X) (hy : PR.Solid Y) (hr : 0<r) :
    cross K X (r • Y)=r*cross K X Y := by
  rw [cross,cross,(scale hk hy hr).1,mixed_scale hk hx hy hr]
  ring

theorem energy (hk : PR.Solid K) (hx : PR.Solid X) (hy : PR.Solid Y) :
    Q K X Y = cross K X X + cross K Y Y - 2*cross K X Y := by
  rw [Q,lin_diff hk hx hy,polar hk hx hy,cross,cross,cross,div_pow]
  ring

theorem diagonal (hk : PR.Solid K) (hx : PR.Solid X) :
    Q K K X = cross K X X := by
  have he := (shift_right hk hk hx (sum_solid hk hx) zero_lt_one
    (fun p => by rw [sum_read hk hx,one_mul,add_comm])).2
  rw [←he,energy hk hk (sum_solid hk hx),cross_add hk hk hk hx,
    cross_add hk (sum_solid hk hx) hk hx,flip K (K+X) K,flip K (K+X) X,
    cross_add hk hk hk hx,cross_add hk hx hk hx,flip K X K]
  ring

theorem basis (hk : PR.Solid K) (hx : PR.Solid X) :
    lin K K=((m+2:ℕ):ℝ)*volume.real K ∧ mixed K X K=((m+1:ℕ):ℝ)*lin K X := by
  have hc : cross K K K=0 := by
    linarith only [diagonal hk hk,energy hk hk hk]
  have h : cross K X K=0 := by
    linarith only [hc,diagonal hk hx,energy hk hk hx,flip K X K]
  have hl := (coeff hk hk).1
  rw [diag hk,add_zero] at hl
  refine ⟨hl,?_⟩
  rw [cross,hl] at h
  have hv := hk.pos
  field_simp at h
  apply mul_left_cancel₀ (show (((m:ℝ)+2)*volume.real K)^2≠0 by positivity)
  push_cast
  linarith only [h]

end Planar.BEM
