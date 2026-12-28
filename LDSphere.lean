import LDRegular

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open KY
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "dim" => Module.finrank ℝ
local notation "R₊" => Ioi (0 : ℝ)
local notation "S" => sphere (0:E) 1

theorem radial_ae {P : E → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ ω ∂μ.toSphere, ∃ r : R₊, P (r.1 • ω.1) := by
  have hm := (measurableSet_singleton (0:E)).compl
  have hc : ∀ᵐ x : ({(0:E)}ᶜ : Set E) ∂μ.comap Subtype.val, P x.1 := by
    rw [← (MeasurableEmbedding.subtype_coe hm).ae_map_iff,
      map_comap_subtype_coe hm]
    exact ae_restrict_of_ae h
  let e := homeomorphUnitSphereProd E
  have he := μ.measurePreserving_homeomorphUnitSphereProd
  have hv : ∀ᵐ z ∂μ.toSphere.prod (Measure.volumeIoiPow (dim E-1)), P (e.symm z).1 := by
    rw [← he.map_eq,e.measurableEmbedding.ae_map_iff]
    simpa using hc
  letI : NeZero (Measure.volumeIoiPow (dim E-1)) := by
    constructor
    intro hz
    have ht := Measure.volumeIoiPow_apply_Iio (dim E-1) (⟨1,mem_Ioi.mpr zero_lt_one⟩ : R₊)
    rw [hz,Measure.coe_zero,Pi.zero_apply] at ht
    exact (ENNReal.ofReal_pos.mpr (show 0<(1:ℝ)^(dim E-1+1)/((↑(dim E-1:ℕ):ℝ)+1)
      by positivity)).ne ht
  filter_upwards [Measure.ae_ae_of_ae_prod hv] with ω hω
  exact hω.exists

/-- Uniqueness of normalized supporting planes along almost all directions.
    Derived directly from one-dimensional corners and Haar disintegration. -/
theorem regular_ae (K : Profile μ) :
    ∀ᵐ ω ∂μ.toSphere, ∃ z, Contact K ω z ∧ Regular K ω z := by
  filter_upwards [radial_ae (touch_unique K),K.ray] with ω hw h
  obtain ⟨r,hr⟩ := hw
  obtain ⟨p,hp⟩ := contact_exists K h
  have hi := mem_interior_iff_mem_nhds.mp K.hi
  have hg := (gauge_eq_one_iff_mem_frontier K.hc hi).mpr
    (show K.r ω • ω.1 ∈ frontier K.body from ⟨subset_closure h.2.1,h.2.2⟩)
  rw [gauge_smul_of_nonneg h.1.le,smul_eq_mul] at hg
  have hu (q : E →L[ℝ] ℝ) (hq : Contact K ω q) : Touch K (r.1 • ω.1) q := by
    refine ⟨hq.1,?_⟩
    rw [map_smul,gauge_smul_of_nonneg r.2.out.le,smul_eq_mul,
      mul_left_cancel₀ h.1.ne' (hq.2.trans hg.symm)]
    rfl
  exact ⟨p,hp,fun q hq => hr q p (hu q hq) (hu p hp)⟩

def normal (K : Profile μ) (ω : S) : E →L[ℝ] ℝ :=
  if h : ∃ z, Contact K ω z then h.choose else 0

theorem normal_ae (K : Profile μ) :
    ∀ᵐ ω ∂μ.toSphere, Contact K ω (normal K ω) ∧ Regular K ω (normal K ω) := by
  filter_upwards [regular_ae K] with ω h
  obtain ⟨p,hp,hz⟩ := h
  have he : ∃ z, Contact K ω z := ⟨p,hp⟩
  rw [normal,dif_pos he,hz _ he.choose_spec]
  exact ⟨hp,hz⟩

end Planar.LD

