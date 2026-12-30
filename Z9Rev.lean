import Z9Trend
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology Classical
namespace Planar.Z9
open Z9S Z8L ND Dimension
set_option maxHeartbeats 1400000
variable {D P Q : Measure ℝ} {p q h k X : ℝ → ℝ} {a b m w t x y : ℝ}

def rev (z : ℝ × ℝ) : ℝ × ℝ := (-z.2,-z.1)
theorem rev_ms : Measurable rev := measurable_snd.neg.prodMk measurable_fst.neg
def normRev (D : Measure ℝ) (X k : ℝ → ℝ) :=
  (ENNReal.ofReal (mass D k)⁻¹) • (coupling D X k).map rev
namespace Trend
variable (H : Trend D X p k)
include H

theorem nz (e : (∫ x, X x*k x ∂D) ≠ 0) : 0 < mass D k := by
  have hn : 0 ≤ mass D k := integral_nonneg nnn
  by_contra! h
  have he : (∫ x, partN k x ∂D) = 0 := h.antisymm hn
  have h₁ := (integral_eq_zero_iff_of_nonneg nnn (part_i H.ik).2).mp he
  have h₂ := (integral_eq_zero_iff_of_nonneg pnn (part_i H.ik).1).mp
    ((equal_mass H.ik H.zk).trans he)
  apply e
  rw [← part_integral H.ms H.mono.measurable H.ixk]
  apply sub_eq_zero.mpr
  apply integral_congr_ae
  filter_upwards [h₁,h₂] with x u v
  simp only [u,v]

theorem prob (hm : 0 < mass D k) : IsProbabilityMeasure (normRev D X k) := by
  letI := H.finite
  constructor
  rw [normRev,Measure.smul_apply,smul_eq_mul,Measure.map_apply rev_ms MeasurableSet.univ,
    preimage_univ,← ENNReal.ofReal_toReal (measure_ne_top (coupling D X k) univ),
    ← Measure.real,H.total,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hm.ne',
    ENNReal.ofReal_one]

theorem rev_order : ∀ᵐ z ∂normRev D X k, z.1 ≤ z.2 := by
  apply Measure.ae_smul_measure
  rw [ae_map_iff rev_ms.aemeasurable (measurableSet_le measurable_fst measurable_snd)]
  obtain ⟨r,hr⟩ := H.sep
  exact hr.mono fun z hz => neg_le_neg (hz.1.trans hz.2)

theorem rev_act (hm : 0 < mass D k) (hh : Measurable h) (hb : Bounded h) :
    mass D k*(∫ z, h (-z.1)-h (-z.2) ∂normRev D X k) = ∫ x, h (X x)*k x ∂D := by
  rw [normRev,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity),
    ← mul_assoc,mul_inv_cancel₀ hm.ne',one_mul,integral_map (f:=fun z : ℝ × ℝ => h (-z.1)-h (-z.2)) rev_ms.aemeasurable
      ((hh.comp measurable_fst.neg).sub (hh.comp measurable_snd.neg)).aestronglyMeasurable]
  simp only [rev,neg_neg,Function.comp_apply]
  exact H.act hh hb

end Trend
end Planar.Z9
