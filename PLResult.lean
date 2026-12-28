import PLLayer

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology
namespace Planar.PL
variable {a b c x y t : ℝ} {A B C : Set ℝ} {f g h : ℝ → ℝ}

private theorem peak_pos (bf : BddAbove (range f)) (nf : ∀ x, 0 ≤ f x) (hf : f ≠ 0) :
    0 < sSup (range f) := by
  apply lt_of_not_ge
  intro he
  apply hf
  exact funext fun x => le_antisymm ((le_csSup bf (mem_range_self x)).trans he) (nf x)

private theorem unit_peak (bf : BddAbove (range f)) (pf : 0 < sSup (range f)) :
    UnitPeak (fun x => f x / sSup (range f)) := by
  refine ⟨fun x => (div_le_one pf).mpr (le_csSup bf (mem_range_self x)),?_⟩
  intro t ht
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f)
    (mul_lt_of_lt_one_left pf ht)
  exact ⟨x,(lt_div_iff₀ pf).mpr hx⟩

/-- One-dimensional Prékopa–Leindler via the layer cake identity.
The suprema need not be attained. -/
theorem prekopa (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hf : Measurable f) (hg : Measurable g) (_hh : Measurable h)
    (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x) (nh : ∀ x, 0 ≤ h x)
    (bf : BddAbove (range f)) (bg : BddAbove (range g))
    (iF : Integrable f) (iG : Integrable g) (iH : Integrable h)
    (H : ∀ x y, (f x)^a*(g y)^b ≤ h (a*x+b*y)) :
    (∫ x, f x)^a*(∫ x, g x)^b ≤ ∫ x, h x := by
  by_cases ef : f = 0
  · simp only [ef,Pi.zero_apply,integral_zero,Real.zero_rpow ha.ne',zero_mul]
    exact integral_nonneg (f:=h) nh
  by_cases eg : g = 0
  · simp only [eg,Pi.zero_apply,integral_zero,Real.zero_rpow hb.ne',mul_zero]
    exact integral_nonneg (f:=h) nh
  have pf := peak_pos bf nf ef
  have pg := peak_pos bg ng eg
  let r := sSup (range f)^a*sSup (range g)^b
  have pr : 0 < r := mul_pos (Real.rpow_pos_of_pos pf _) (Real.rpow_pos_of_pos pg _)
  have H' (x y : ℝ) : (f x/sSup (range f))^a*(g y/sSup (range g))^b ≤ h (a*x+b*y)/r := by
    rw [Real.div_rpow (nf x) pf.le,Real.div_rpow (ng y) pg.le,div_mul_div_comm]
    exact div_le_div_of_nonneg_right (H x y) pr.le
  have hl := layer ha hb hab (hf.div_const _) (hg.div_const _)
    (fun x => div_nonneg (nf x) pf.le) (fun x => div_nonneg (ng x) pg.le)
    (fun x => div_nonneg (nh x) pr.le) (unit_peak bf pf) (unit_peak bg pg)
    (iF.div_const _) (iG.div_const _) (iH.div_const r) H'
  rw [integral_div,integral_div,integral_div,Real.div_rpow (integral_nonneg (f:=f) nf) pf.le,
    Real.div_rpow (integral_nonneg (f:=g) ng) pg.le,div_mul_div_comm] at hl
  exact (div_le_div_iff_of_pos_right pr).mp hl

end Planar.PL
