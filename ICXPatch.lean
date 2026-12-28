import ICXBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICX
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p : Space n}
  {F G : Dir n → ℝ} {D : Dual n → ℝ} {ε : ℝ}

/-- A measurable normal representative is needed only on the stated part
of the angular domain. No global integrability of this extension is imposed. -/
def FactoredOn (K : Set (Space n)) (C : Set (Dir n)) (F : Dir n → ℝ) :=
  ∃ f : Dual n → ℝ, Measurable f ∧ ∀ᵐ ω ∂(σ n).restrict C, F ω = f (nu K 0 ω)

theorem glue (hk : PR.Solid K) (hz : 0∈interior K)
    (hf : FactoredOn K (supportMask K p) F) (hg : FactoredOn K (supportMask K p)ᶜ G) :
    Factored K ((supportMask K p).piecewise F G) := by
  obtain ⟨f,hm,ha⟩ := hf
  obtain ⟨g,hn,hb⟩ := hg
  have hc := (mask_compact hz hk p).measurableSet
  let C := {l : Dual n | l p = 1}
  have hl : MeasurableSet C :=
    (isClosed_eq (ContinuousLinearMap.apply ℝ ℝ p).continuous continuous_const).measurableSet
  refine ⟨C.piecewise f g,hm.piecewise hl hn,?_⟩
  filter_upwards [mask_ae hk hz,(ae_restrict_iff' hc).mp ha,(ae_restrict_iff' hc.compl).mp hb]
    with ω hω hw hw'
  have hh : nu K 0 ω ∈ C ↔ ω∈supportMask K p := hω p
  by_cases h : ω∈supportMask K p
  · simpa [Set.piecewise,h,hh.mpr h] using hw h
  · simpa [Set.piecewise,h,mt hh.mp h] using hw' h

theorem glue_nonneg (hk : PR.Solid K) (hz : 0∈interior K)
    (hs : ∀ᵐ ω ∂(σ n).restrict (supportMask K p), 0 ≤ F ω) (G : Dir n → ℝ) :
    ∀ᵐ ω ∂(σ n).restrict (supportMask K p), 0 ≤ ((supportMask K p).piecewise F G) ω := by
  filter_upwards [hs,ae_restrict_mem (mask_compact hz hk p).measurableSet] with ω hω hw
  simpa [Set.piecewise,hw] using hω

theorem glue_nonpos (hk : PR.Solid K) (hz : 0∈interior K)
    (hs : ∀ᵐ ω ∂(σ n).restrict (supportMask K p), F ω ≤ 0) :
    ∀ᵐ ω ∂σ n, ((supportMask K p).piecewise F 0) ω ≤ 0 := by
  filter_upwards [(ae_restrict_iff' (mask_compact hz hk p).measurableSet).mp hs] with ω hω
  by_cases h : ω∈supportMask K p
  · simpa [Set.piecewise,h] using hω h
  · simp [Set.piecewise,h]

end Planar.ICX
