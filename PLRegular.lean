import PLInfinite
import Mathlib.MeasureTheory.Measure.RegularityCompacts

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.PL
open QP
variable {P : Measure SeqR} [IsProbabilityMeasure P] {A B C : Set SeqR} {a b : ℝ}

private theorem compact_test (hA : MeasurableSet A) {q : ℝ → ℝ} {d : ℝ}
    (hq : Continuous q) (h : ∀ K ⊆ A, IsCompact K → q (P.real K) ≤ d) :
    q (P.real A) ≤ d := by
  let E := {t | q t ≤ d}
  have hc : IsClosed E := isClosed_le hq continuous_const
  have hm : P.real A ∈ closure E := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hu := ENNReal.ofReal_pos.mpr hε
    obtain ⟨K,hK,hk,hi⟩ := hA.exists_isCompact_lt_add (measure_ne_top P A) hu.ne'
    refine ⟨P.real K,h K hK hk,?_⟩
    have ht := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by finiteness)).mpr hi
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε.le] at ht
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hK))]
    exact (sub_lt_iff_lt_add').mpr ht
  rwa [hc.closure_eq] at hm

/-- Setwise log-concavity on arbitrary measurable sets, by inner regularity
of the process measure on the countable product. The target may be an
arbitrary superset of all affine combinations. -/
theorem LC.measurable (hp : LC P) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (H : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) :
    P.real A ^ a * P.real B ^ b ≤ P.real C := by
  refine compact_test (P:=P) hA (q:=fun t => t^a * P.real B^b)
    (Continuous.mul (continuous_id.rpow_const fun _ => Or.inr ha.le) continuous_const) ?_
  intro K hK hk
  refine compact_test (P:=P) hB (q:=fun t => P.real K^a * t^b)
    (Continuous.mul continuous_const (continuous_id.rpow_const fun _ => Or.inr hb.le)) ?_
  intro J hJ hj
  refine le_trans (hp K J hk hj a b ha hb hab) (measureReal_mono ?_)
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact H x (hK hx) y (hJ hy)

end Planar.PL
