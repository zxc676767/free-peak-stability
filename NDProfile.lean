import NDBM
import NDLevels

/-! Concavity of the Euclidean level radius in the T coordinate, with
the boundary ratio estimate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND

open Dimension Ref
variable {n : ℕ} {s : ℝ} {f : Space n → ℝ}

theorem Law.mid (h : Law s f) (hn : 0 < n) {x y z a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (he : a*T s x + b*T s y = T s z) :
    a*rad f x + b*rad f y ≤ rad f z :=
  let _ := hz
  bm hn (h.level_compact x) (h.level_compact y) (h.level_compact z)
    (h.level_convex x) (h.level_convex y) (h.level_convex z) (h.vol_pos hx)
    (h.vol_pos hy) ha hb hab (h.level_mix ha hb hab he)

theorem Law.ratio (h : Law s f) (hn : 0 < n) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    T s x * rad f y ≤ T s y * rad f x := by
  have hy := T_pos s (hx.trans hxy)
  have hr := (div_pos (T_pos s hx) hy).le
  have h' := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hr n) (h.vol_pos (hx.trans hxy)).le)
    (h.vol_ratio hx hxy) (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) n))
  rw [Real.mul_rpow (pow_nonneg hr n) (h.vol_pos (hx.trans hxy)).le,
    Real.pow_rpow_inv_natCast hr hn.ne',div_mul_eq_mul_div,div_le_iff₀ hy] at h'
  rw [rad,rad,one_div,mul_comm (T s y)]
  exact h'

end Planar.ND