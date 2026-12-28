import Sharp
import Legacy

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JX
variable {n : ℕ} {a b c x y t : ℝ}


variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ}

/-- The usual CDF and the strict CDF agree almost everywhere in the
threshold, without an atomlessness assumption on the law. -/
theorem cdf_ae (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (fun t : ℝ => μ.real (Iic t)) =ᵐ[volume] cdfL μ := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
  have hh : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂μ, t ≠ x := by
    apply (Measure.ae_ae_comm hm).mpr
    filter_upwards with x
    exact measure_zero_iff_ae_nmem.mp (measure_singleton x)
  filter_upwards [hh] with t ht
  apply measureReal_congr
  filter_upwards [ht] with x hx
  exact propext ⟨fun h => lt_of_le_of_ne h (Ne.symm hx),fun h => le_of_lt h⟩

/-- Weighted cumulative past extropy on the unit interval, with
weight t^q and conventional multiplier -1/2. -/
def past (μ : Measure ℝ) (q : ℝ) : ℝ :=
  (-1/2) * ∫ t in Ioo (0:ℝ) 1, t^q * μ.real (Iic t)^2

theorem past_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : ℝ) :
    piM q (fun t => cdfL μ t ^ 2) = -2*(q+1)*past μ q := by
  have h : (∫ t in Ioo (0:ℝ) 1, t^q * μ.real (Iic t)^2) =
      ∫ t in Ioo (0:ℝ) 1, t^q * cdfL μ t ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (cdf_ae μ)] with t ht
    rw [show μ.real (Iic t) = cdfL μ t from ht]
  rw [past,h,piM]
  simp only [mul_assoc,integral_const_mul]
  ring

theorem related (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    momW μ q + (1-momR μ q)^2 = -2*(q+1)*past μ q ∧
    (∫ x : ℝ × ℝ, min x.1 x.2 ^ (2*q) ∂(μ.prod μ)) ≤ momR μ q ^ 2 := by
  refine ⟨?_,minPow_bound hs hq⟩
  rw [← past_eq,← layer_W hs hq,layer_R hs hq,sub_add_cancel]

end Planar.JX
