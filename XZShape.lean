import XZDeriv

noncomputable section
open Set Filter Real
open scoped Topology
namespace Planar.XZ
variable {x y r a : ℝ}

private theorem rate_sign (hx : 1≤x) (hh : H x<0) : 0<R x/x^6 := by
  by_contra! h
  have hm : MonotoneOn H (Icc 1 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (H_deriv (zero_lt_one.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (H_deriv (zero_lt_one.trans_le (interior_subset ht).1)).hasDerivWithinAt)
    intro t ht
    have ht₁ : t∈Icc 1 x := interior_subset ht
    have ht' := zero_lt_one.trans_le ht₁.1
    have hl := (ratio_mono (mem_Ici.mpr ht₁.1) (mem_Ici.mpr hx) ht₁.2).trans h
    have hr : R t ≤ 0 := by simpa using (div_le_iff₀ (pow_pos ht' 6)).mp hl
    exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hr))
      (by positivity)
  have h₀ : H 1=0 := by norm_num [H]
  exact (not_lt_of_ge ((le_of_eq h₀.symm).trans
    (hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx))) hh

/-- The logarithmic error can only change from increasing to decreasing. -/
theorem no_return (hx : 1≤x) (hxy : x≤y) (hh : H x<0) : H y<0 := by
  have hr := rate_sign hx hh
  have hm : AntitoneOn H (Ici x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun t ht => (H_deriv (zero_lt_one.trans_le (hx.trans ht))).continuousAt.continuousWithinAt)
      (fun t ht => (H_deriv (zero_lt_one.trans_le (hx.trans (interior_subset ht)))).hasDerivWithinAt)
    intro t ht
    have ht₁ : x≤t := interior_subset ht
    have ht' := zero_lt_one.trans_le (hx.trans ht₁)
    have hl := hr.trans_le (ratio_mono (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans ht₁)) ht₁)
    have hr' : 0<R t := (div_pos_iff_of_pos_right (pow_pos ht' 6)).mp hl
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hr'.le)) (by positivity)
  exact (hm left_mem_Ici (mem_Ici.mpr hxy) hxy).trans_lt hh

theorem increasing (hh : 0≤H x) : MonotoneOn G (Ioc 1 x) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
    (fun t ht => (G_deriv ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (G_deriv (interior_subset ht).1).hasDerivWithinAt)
  intro t ht
  have ht' : t∈Ioc 1 x := interior_subset ht
  have hn : 0≤H t := le_of_not_gt (fun h => not_lt.mpr hh (no_return ht'.1.le ht'.2 h))
  have ht₀ := zero_lt_one.trans ht'.1
  positivity

theorem decreasing (hx : 1<x) (hh : H x<0) : AntitoneOn G (Ici x) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun t ht => (G_deriv (hx.trans_le ht)).continuousAt.continuousWithinAt)
    (fun t ht => (G_deriv (hx.trans_le (interior_subset ht))).hasDerivWithinAt)
  intro t ht
  have ht' : x≤t := interior_subset ht
  have ht₀ := zero_lt_one.trans (hx.trans_le ht')
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (no_return hx.le ht' hh).le) (sq_nonneg _)

end Planar.XZ
