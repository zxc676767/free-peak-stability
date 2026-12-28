import KYProfile
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Convex.Measure

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open KY
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "dim" => Module.finrank ℝ
local notation "R₊" => Ioi (0 : ℝ)
local notation "S" => sphere (0:E) 1

/-- A useful form of polar integration in arbitrary finite dimensional
    real normed spaces, with the actual Haar-induced angular measure. -/
theorem polar_integral {f : E → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∫ ω : S, ∫ r : R₊, f (r.1 • ω.1)
        ∂Measure.volumeIoiPow (dim E - 1) ∂μ.toSphere := by
  let e := homeomorphUnitSphereProd E
  let g := fun z : S × R₊ => f (e.symm z).1
  have he := μ.measurePreserving_homeomorphUnitSphereProd
  have hc : g ∘ e = (f ∘ Subtype.val : ({(0:E)}ᶜ : Set E) → ℝ) := by
    ext x
    simp [g]
  have hi : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (dim E - 1))) := by
    rw [← he.map_eq,e.measurableEmbedding.integrable_map_iff,hc]
    exact (integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton _).compl).mp hf.integrableOn
  calc
    _ = ∫ x : ({(0:E)}ᶜ : Set E), f x.1 ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,
        restrict_compl_singleton]
    _ = ∫ z, g z ∂μ.toSphere.prod (Measure.volumeIoiPow (dim E - 1)) := by
      rw [← he.integral_comp e.measurableEmbedding g]
      exact integral_congr_ae (Eventually.of_forall fun x => (congrFun hc x).symm)
    _ = _ := integral_prod g hi

/-- Canonical spherical parameterization of a compact convex set with
    the origin in its interior. Translation is handled before this step. -/
abbrev Profile (μ : Measure E) := KY.Profile μ.toSphere (fun ω : S => ω.1)

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] [MeasurableSpace E] in
theorem gauge_sphere_pos {K : Set E} (hk : IsCompact K)
    (hi : (0:E) ∈ interior K) (ω : S) : 0 < gauge K ω.1 := by
  rw [gauge_pos (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hi))
    ((NormedSpace.isVonNBounded_iff ℝ).mpr hk.isBounded)]
  intro h
  simpa [h] using norm_eq_of_mem_sphere ω

def ofBody (μ : Measure E) {K : Set E} (hc : Convex ℝ K)
    (hi : (0:E) ∈ interior K) (hk : IsCompact K) : Profile μ where
  body := K
  hc := hc
  hi := hi
  hk := hk
  r := fun ω => (gauge K ω.1)⁻¹
  ray := by
    refine Eventually.of_forall fun ω => ?_
    have h := gauge_sphere_pos hk hi ω
    have h₁ : gauge K ((gauge K ω.1)⁻¹ • ω.1) = 1 := by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr h.le),smul_eq_mul,inv_mul_cancel₀ h.ne']
    have h₂ := (gauge_eq_one_iff_mem_frontier hc (mem_interior_iff_mem_nhds.mp hi)).mp h₁
    exact ⟨inv_pos.mpr h,by simpa [hk.isClosed.closure_eq] using h₂.1,h₂.2⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem gauge_ray (K : Profile μ) :
    ∀ᵐ ω ∂μ.toSphere, 0 < K.r ω ∧
    ∀ r : R₊, r.1 • ω.1 ∈ interior K.body ↔ r.1 < K.r ω := by
  filter_upwards [K.ray] with ω h
  have hi := mem_interior_iff_mem_nhds.mp K.hi
  have hg := (gauge_eq_one_iff_mem_frontier K.hc hi).mpr
    (show K.r ω • ω.1 ∈ frontier K.body from ⟨subset_closure h.2.1,h.2.2⟩)
  rw [gauge_smul_of_nonneg h.1.le,smul_eq_mul] at hg
  refine ⟨h.1,fun r => ?_⟩
  rw [← gauge_lt_one_iff_mem_interior K.hc hi,gauge_smul_of_nonneg r.2.out.le,
    smul_eq_mul]
  conv_lhs => rhs; rw [← hg]
  exact mul_lt_mul_iff_of_pos_right (gauge_sphere_pos K.hk K.hi ω)

end Planar.LD

