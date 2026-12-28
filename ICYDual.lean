import ICYWeight
import IBHWhole
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICY
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p z x : Space n}
  {F R : Dir n → ℝ} {s c b ε : ℝ} {W : NJ.Edge n}

/-- An explicitly Borel dual contact set. -/
def level (p : Space n) : Set (Dual n) := {l : Dual n | l p = 1}

theorem level_meas (p : Space n) : MeasurableSet (level p) :=
  (isClosed_eq (ContinuousLinearMap.apply ℝ ℝ p).continuous continuous_const).measurableSet

theorem extract_dual (hk : PR.Solid K) (hz : 0∈interior K)
    (hi : Integrable R (σ n)) (hf : ICX.Factored K R) :
    ∃ f : Dual n → ℝ, Measurable f ∧ Integrable f ((IBF.weight K).map (nu K 0)) ∧
      ∀ᵐ ω ∂IBF.weight K, R ω = f (nu K 0 ω) := by
  obtain ⟨f,hm,ha⟩ := hf
  have he := ha.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr (IBH.weight_ac K))
  have hn := (nu_meas K 0).mono' (IBH.weight_ac K)
  exact ⟨f,hm,(integrable_map_measure hm.aestronglyMeasurable hn).mpr
    (((ICX.weight_int_iff hk hz).mpr hi).congr he),he⟩

theorem dual_data {f : Dual n → ℝ} (p : Space n) (s c : ℝ)
    (hi : Integrable f ((IBF.weight K).map (nu K 0))) :
    Integrable (IDE.alpha n s c (level p) f) ((IBF.weight K).map (nu K 0)) ∧
    Integrable (IDE.gamma n s c (level p) f) ((IBF.weight K).map (nu K 0)) ∧
    ∀ᵐ l ∂(IBF.weight K).map (nu K 0), l p ≠ 1 → IDE.gamma n s c (level p) f l = 0 := by
  obtain ⟨hN,hZ,_⟩ := IDE.parts hi (level_meas p)
  refine ⟨(hi.pos_part.mul_const _).sub (hN.mul_const _),(hZ.mul_const _).neg,
    Eventually.of_forall fun l hl => ?_⟩
  simp [IDE.gamma,IDE.Zpart,level,hl]

theorem dual_field {f : Dual n → ℝ} (hk : PR.Solid K) (hz : 0∈interior K)
    (he : ∀ᵐ ω ∂IBF.weight K, R ω = f (nu K 0 ω)) (p : Space n) (s c : ℝ) :
    ∀ᵐ ω ∂IBF.weight K,
      IDE.alpha n s c (supportMask K p) R ω = IDE.alpha n s c (level p) f (nu K 0 ω) ∧
      IDE.gamma n s c (supportMask K p) R ω = IDE.gamma n s c (level p) f (nu K 0 ω) := by
  have ht := (mask_ae hk hz).filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr (IBH.weight_ac K))
  filter_upwards [ht,he] with ω hν hω
  have h : nu K 0 ω ∈ level p ↔ ω∈supportMask K p := hν p
  simp only [IDE.alpha,IDE.Npart,IDE.gamma,IDE.Zpart,Set.indicator,mem_compl_iff,hω,h,
    and_self]

end Planar.ICY
