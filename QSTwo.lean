import QSShift

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QS
variable {n : ℕ} {a b x y z t u p : ℝ}


variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X : Ω → ℝ} {Y : Ω' → ℝ}

theorem two_sided (hx : Measurable X) (hy : Measurable Y)
    (hx2 : Integrable (fun x => (X x)^2) μ) (hy2 : Integrable (fun y => (Y y)^2) ν)
    (ho : Center.ConvexOrder μ X ν Y) (hu : 0 < u) (t : ℝ) :
    let d := ((∫ y, (Y y)^2 ∂ν) - (∫ x, (X x)^2 ∂μ))/u^2
    ν.real {y | Y y ≤ t-u} - d ≤ μ.real {x | X x ≤ t} ∧
    μ.real {x | X x ≤ t} ≤ ν.real {y | Y y ≤ t+u} + d := by
  have hm (t : ℝ) : MeasurableSet {x | X x ≤ t} := measurableSet_le hx measurable_const
  have hg (t : ℝ) : MeasurableSet {y | Y y ≤ t} := measurableSet_le hy measurable_const
  constructor
  · have h := shift (t:=t) hx hy hx2 hy2 ho (by norm_num : (-1:ℝ)^2=1)
      hu.le (hm t) (hg (t-u))
      (by intro x he; simp only [mem_setOf_eq,not_le] at he; linarith)
      (by intro y he; simp only [mem_setOf_eq] at he; linarith)
    rw [sub_le_comm,le_div_iff₀ (by positivity : 0 < u^2)]
    linarith only [h]
  have h := shift (t:=t) hx hy hx2 hy2 ho (by norm_num : (1:ℝ)^2=1)
    hu.le (hm t).compl (hg (t+u)).compl
    (by intro x he; simp only [mem_compl_iff,mem_setOf_eq,not_not] at he; linarith)
    (by intro y he; simp only [mem_compl_iff,mem_setOf_eq,not_le] at he; linarith)
  rw [measureReal_compl (hm t),measureReal_compl (hg (t+u)),measureReal_univ_eq_one,
    measureReal_univ_eq_one] at h
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < u^2)]
  linarith only [h]

end Planar.QS
