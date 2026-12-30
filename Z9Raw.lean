import Z9Result
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology Classical
namespace Planar.Z9
open Z9S Z8L ND Dimension
set_option maxHeartbeats 1400000
variable {D P Q : Measure ℝ} {p q h k X : ℝ → ℝ} {a b m w t x y : ℝ}

open Z8C JI Z7D
variable {n : ℕ} {f : Space n → ℝ}
theorem same_input (hn : 0 < n) (hf : Law 0 f) :
    Raw f ∧ varentropy f = BL.variance f ∧ rawKol f = QC.kol f := by
  have hc := centered_shannon hf hn (by simp)
  have he : varentropy f = BL.variance f := by
    rw [varentropy,BL.variance]
    exact integral_congr_ae (hc.pow_const 2)
  refine ⟨⟨hf.nonneg,hf.mass,hf.shape.2.1 rfl⟩,he,?_⟩
  rw [rawKol,he,QC.kol]
  congr 1
  funext t
  have ht : (sampling f).real
      {x | (-Real.log (f x)-shannon f)/Real.sqrt (BL.variance f) ≤ t} =
      QC.cdf f t := by
    rw [QC.cdf,Measure.real,Measure.real]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hc] with x hx
    change ((-Real.log (f x)-shannon f)/Real.sqrt (BL.variance f) ≤ t) =
      ((information f x-BL.mean f)/Real.sqrt (BL.variance f) ≤ t)
    rw [hx]
  rw [ht]

def rawOK (C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ, Raw f → 0 < varentropy f →
    rawKol f ≤ C*(1/Real.sqrt n+(1-varentropy f/n))

theorem raw_least : IsLeast {C | rawOK C} best := by
  constructor
  · intro n hn f hf hv
    exact (raw_strict hn hf hv).le
  intro c hc
  apply least.2
  intro n hn f hf hv
  obtain ⟨hr,he,hk⟩ := same_input hn hf
  have hu := hc n hn f hr (he.symm ▸ hv)
  rw [he,hk] at hu
  exact hu

theorem raw_gap (hn : 0 < n) (hf : Raw f) (hv : Real.sqrt n < varentropy f) :
    rawKol f ≤ 0.53*(1/Real.sqrt n+(1-varentropy f/n)) := by
  obtain ⟨u,hu,he,hk,_⟩ := raw_transfer hn hf
  rw [hk,he]
  rw [he] at hv
  exact gap n hn u hu hv

end Planar.Z9
#print axioms Planar.Z9.raw_least
#print axioms Planar.Z9.raw_gap
