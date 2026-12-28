import JZStats

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JZ
open QP Dimension
variable {n : ℕ} {ν : Measure (Vec n)} {p : Vec n → ℝ}


variable [IsProbabilityMeasure ν]

/-- The two coordinate conventions for information have identical centered laws. -/
theorem transfer (h : QP.Density ν p) (hc : UpperSemicontinuous p) :
    ∃ f : Space n → ℝ, ND.Law 0 f ∧ ν = (sampling f).map (fun x i => x i) ∧
      QP.variance ν p = BL.variance f ∧ (∀ t, (stdLaw ν p).real (Iic t) = QC.cdf f t) :=
  ⟨euclidean p,law h hc,(sampling_mp h).map_eq.symm,variance_eq h hc,cdf_eq h hc⟩

theorem kol_eq (h : QP.Density ν p) (hc : UpperSemicontinuous p) :
    (⨆ t : ℝ, |(stdLaw ν p).real (Iic t) - QC.Phi t|) = QC.kol (euclidean p) := by
  simp only [QC.kol,cdf_eq h hc]

theorem transfer_law (h : QP.Density ν p) (hc : UpperSemicontinuous p) :
    ∃ f : Space n → ℝ, ND.Law 0 f ∧ ν = (sampling f).map (fun x i => x i) ∧
      QP.variance ν p = BL.variance f ∧
      stdLaw ν p = (sampling f).map (QC.standardized f) ∧
      (∀ t, (stdLaw ν p).real (Iic t) = QC.cdf f t) ∧
      (⨆ t : ℝ, |(stdLaw ν p).real (Iic t) - QC.Phi t|) = QC.kol f :=
  ⟨euclidean p,law h hc,(sampling_mp h).map_eq.symm,variance_eq h hc,std_law_eq h hc,
    cdf_eq h hc,kol_eq h hc⟩

end Planar.JZ
