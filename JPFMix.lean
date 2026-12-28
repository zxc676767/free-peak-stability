import JPRealize
import JGBase
import Mathlib.MeasureTheory.Measure.RegularityCompacts

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.JP
open QP
variable {k n : ℕ} {P : Measure (Vec k)} [IsProbabilityMeasure P] {A B C : Set (Vec k)} {a b : ℝ}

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


open JH

theorem S_mix (k : ℕ) (x y : Vec k) (a b : ℝ) :
    S k (a • x + b • y) = a * S k x + b * S k y := by
  simp [S,Finset.sum_add_distrib,Finset.mul_sum]

theorem F_mix (k : ℕ) (x y : ℝ) (ha : 0 < a) (hb : 0 < b) (he : a+b=1) :
    JH.F k x ^ a * JH.F k y ^ b ≤ JH.F k (a*x+b*y) := by
  have h : Cert (raw k) ((raw k).map (sumE k)) k (2*k) :=
    ⟨inferInstance,_,expo k,(expo k).moments.meas,rfl⟩
  obtain ⟨p,hp,_⟩ := h.realize
  unfold JH.F
  refine compact_test (P:=raw k) (measurableSet_le (S_meas k) measurable_const)
    (q:=fun t => t^a * JH.F k y^b)
    (Continuous.mul (continuous_id.rpow_const fun _ => Or.inr ha.le) continuous_const) ?_
  intro K hK hk
  refine compact_test (P:=raw k) (measurableSet_le (S_meas k) measurable_const)
    (q:=fun t => (raw k).real K ^ a * t^b)
    (Continuous.mul continuous_const (continuous_id.rpow_const fun _ => Or.inr hb.le)) ?_
  intro J hJ hj
  refine le_trans (PL.finite_lc hp K J hk hj a b ha hb he) (measureReal_mono ?_)
  rintro _ ⟨u,hu,v,hv,rfl⟩
  change S k _ ≤ _
  rw [S_mix]
  exact add_le_add (mul_le_mul_of_nonneg_left (hK hu) ha.le)
    (mul_le_mul_of_nonneg_left (hJ hv) hb.le)

end Planar.JP
