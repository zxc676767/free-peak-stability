import BEMEnergy
import Mathlib.Algebra.QuadraticDiscriminant
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEM
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}


theorem pencil (hk : PR.Solid K) (hx : PR.Solid X) (ha : PR.Solid A) (hb : PR.Solid B)
    (hr : 0<r) :
    0 ≤ Q K K X * (r*r) + 2*(cross K X B-cross K X A)*r + Q K A B := by
  have hu := solid_scaled hx hr
  have h := OQ.positive hk ha (sum_solid hb hu)
  rw [energy hk ha (sum_solid hb hu),cross_add hk (sum_solid hb hu) hb hu,
    cross_add hk ha hb hu,flip K (B+r • X) B,flip K (B+r • X) (r • X),
    cross_add hk hb hb hu,cross_add hk hu hb hu,cross_scale hk hb hx hr,
    cross_scale hk hu hx hr,cross_scale hk ha hx hr,flip K (r • X) B,
    flip K (r • X) X,cross_scale hk hb hx hr,cross_scale hk hx hx hr] at h
  rw [diagonal hk hx,energy hk ha hb,flip K X B,flip K X A]
  linarith only [h]

theorem cauchy (hk : PR.Solid K) (hx : PR.Solid X) (ha : PR.Solid A) (hb : PR.Solid B) :
    |cross K X B-cross K X A| ≤ Real.sqrt (Q K K X)*Real.sqrt (Q K A B) := by
  have h (r : ℝ) :
      0 ≤ Q K K X * (r*r) + 2*(cross K X B-cross K X A)*r + Q K A B := by
    rcases lt_trichotomy 0 r with h|h|h
    · exact pencil hk hx ha hb h
    · rw [←h];simpa using OQ.positive hk ha hb
    have he := pencil hk hx hb ha (neg_pos.mpr h)
    rw [Q_symm _ hb ha] at he
    linarith only [he]
  have hv := discrim_le_zero h
  rw [discrim] at hv
  rw [←Real.sqrt_mul (OQ.positive hk hk hx),←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith only [hv])

end Planar.BEM
