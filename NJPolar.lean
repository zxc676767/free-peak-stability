import NJSegment
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

abbrev Dir (n : ℕ) := ↥(sphere (0:Space n) 1)
abbrev σ (n : ℕ) := (volume : Measure (Space n)).toSphere
local notation "Ipos" => Ioi (0:ℝ)

def weight (n : ℕ) (t : ℝ) := Real.toNNReal (t^(Module.finrank ℝ (Space n)-1))
def along (z : Space n) (g : Space n → ℝ) (ω : Dir n) (t : ℝ) :=
  weight n t • g (z+t • ω.1)
def rad (z : Space n) (g : Space n → ℝ) (ω : Dir n) :=
  ∫ t in Ipos, along z g ω t

variable [Nontrivial (Space n)] {g : Space n → ℝ} {ω : Dir n}

theorem polar (z : Space n) (hi : Integrable g) :
    Integrable (rad z g) (σ n) ∧ (∫ ω, rad z g ω ∂σ n) = ∫ x, g x ∧
    ∀ᵐ ω ∂σ n, IntegrableOn (along z g ω) Ipos := by
  let k := Module.finrank ℝ (Space n)-1
  let f := fun x => g (z+x)
  have hf : Integrable f :=
    ((measurePreserving_add_left volume z).integrable_comp hi.1).mpr hi
  let e := homeomorphUnitSphereProd (Space n)
  let u := fun p : Dir n × Ipos => f (p.2.1 • p.1.1)
  have he := (volume : Measure (Space n)).measurePreserving_homeomorphUnitSphereProd
  have hc : u ∘ e = (f ∘ Subtype.val : ({(0:Space n)}ᶜ : Set (Space n)) → ℝ) := by
    ext x
    change f (e.symm (e x)).1 = _
    simp
  have hu : Integrable u ((σ n).prod (Measure.volumeIoiPow k)) := by
    rw [← he.map_eq,e.measurableEmbedding.integrable_map_iff,hc]
    exact (integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton _).compl).mp hf.integrableOn
  have hm : Measurable (fun t : Ipos => Real.toNNReal (t.1^k)) :=
    (measurable_subtype_coe.pow_const _).real_toNNReal
  have hq (ω : Dir n) : rad z g ω = ∫ t, u (ω,t) ∂Measure.volumeIoiPow k := by
    rw [rad,← integral_subtype_comap measurableSet_Ioi]
    simp only [Measure.volumeIoiPow,ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul hm]
    rfl
  refine ⟨?_,?_,?_⟩
  · exact hu.integral_prod_left.congr (Eventually.of_forall fun ω => (hq ω).symm)
  · simp_rw [hq]
    rw [← LD.polar_integral hf]
    exact integral_add_left_eq_self g z
  filter_upwards [hu.prod_right_ae] with ω hω
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  simp only [Measure.volumeIoiPow,ENNReal.ofReal] at hω
  exact (integrable_withDensity_iff_integrable_smul hm).mp hω

omit [Nontrivial (Space n)] in
theorem ray_diff (z : Space n) (hF : LipschitzWith L F) :
    ∀ᵐ ω : Dir n ∂σ n, ∀ᵐ t ∂volume.restrict Ipos,
      DifferentiableAt ℝ F (z+t • ω.1) := by
  have hd := (measurePreserving_add_left volume z).quasiMeasurePreserving.ae
    (hF.ae_differentiableAt (μ:=volume))
  let e := homeomorphUnitSphereProd (Space n)
  have he := (volume : Measure (Space n)).measurePreserving_homeomorphUnitSphereProd
  have hm := (measurableSet_singleton (0:Space n)).compl
  have hu : ∀ᵐ p : Dir n × Ipos ∂(σ n).prod
      (Measure.volumeIoiPow (Module.finrank ℝ (Space n)-1)),
      DifferentiableAt ℝ F (z+(e.symm p).1) := by
    rw [← he.map_eq,e.measurableEmbedding.ae_map_iff]
    simp only [Homeomorph.symm_apply_apply]
    rw [← (MeasurableEmbedding.subtype_coe hm).ae_map_iff
      (p:=fun x => DifferentiableAt ℝ F (z+x)),map_comap_subtype_coe hm]
    exact ae_restrict_of_ae hd
  filter_upwards [Measure.ae_ae_of_ae_prod hu] with ω hω
  rw [← map_comap_subtype_coe measurableSet_Ioi,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).ae_map_iff]
  rw [Measure.volumeIoiPow,ae_withDensity_iff (measurable_subtype_coe.pow_const _).ennreal_ofReal] at hω
  filter_upwards [hω] with t ht
  exact ht (ENNReal.ofReal_pos.mpr (pow_pos t.2.out _)).ne'

end Planar.NJ

