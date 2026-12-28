import PJCone

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PJ
open Dimension NP NJ KY LD LY OD
variable {G : Profile₂} {p : Dual 2} {a b x y z : Space 2}
  {S : Set (Space 2)} {t : ℝ} {ω : Dir 2}

/-- A continuous representative of the a.e. radial position. -/
def pos (G : Profile₂) (ω : Dir 2) : Space 2 := rep G ω • ω.1

theorem pos_cont (G : Profile₂) : Continuous (pos G) :=
  (rep_cont G).smul continuous_subtype_val

def weights (G : Profile₂) (p : Dual 2) :=
  (pos G ⁻¹' facet G p).indicator (fun ω => (rep G ω)^2)

theorem weights_meas (G : Profile₂) (p : Dual 2) : Measurable (weights G p) :=
  ((rep_cont G).pow 2).measurable.indicator
    ((pos_cont G).measurable (facet_compact G p).measurableSet)

theorem weights_nn (G : Profile₂) (p : Dual 2) (ω : Dir 2) : 0 ≤ weights G p ω := by
  unfold weights indicator
  split_ifs <;> positivity

theorem weights_int (G : Profile₂) (p : Dual 2) : Integrable (weights G p) (σ 2) :=
  (((rep_cont G).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).indicator
      ((pos_cont G).measurable (facet_compact G p).measurableSet)

def law (G : Profile₂) (p : Dual 2) : Measure (Space 2) :=
  ((σ 2).withDensity (fun ω => ENNReal.ofReal (weights G p ω))).map (pos G)

instance finite_law (G : Profile₂) (p : Dual 2) : IsFiniteMeasure (law G p) := by
  constructor
  rw [law,Measure.map_apply (pos_cont G).measurable MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (weights_int G p)
      (Eventually.of_forall (weights_nn G p))]
  exact ENNReal.ofReal_lt_top

theorem law_integral (G : Profile₂) (p : Dual 2) {φ : Space 2 → ℝ} (hf : Measurable φ) :
    (∫ y, φ y ∂law G p) =
      ∫ ω : Dir 2, weights G p ω * φ (pos G ω) ∂σ 2 := by
  rw [law,integral_map (pos_cont G).measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (weights_meas G p).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weights_nn G p _),smul_eq_mul]

theorem normal_integral (hp : p ∈ bodyPolar G.body) {φ : Space 2 → ℝ} (hf : Measurable φ) :
    (∫ ω : Dir 2, if normal G ω = p then (G.r ω)^2*φ (location G ω) else 0 ∂σ 2) =
      ∫ y, φ y ∂law G p := by
  rw [law_integral G p hf]
  apply integral_congr_ae
  filter_upwards [normal_iff hp,rep_ae G] with ω hn hr
  have he : location G ω = pos G ω := by rw [location,pos,hr]
  by_cases hω : location G ω ∈ facet G p <;>
    simp [hn,hω,weights,indicator,← he,hr]

theorem law_closed (hp : p ∈ bodyPolar G.body) (hs : IsClosed S) :
    (law G p).real S = 2 * volume.real (NI.cone (facet G p ∩ S)) := by
  have hf : Measurable (bit S) := measurable_const.indicator hs.measurableSet
  have hh := (facet_compact G p).inter_right hs
  rw [← bit_mass hs.measurableSet,← normal_integral hp hf,
    ← cone_mass hp hh inter_subset_left]
  apply integral_congr_ae
  filter_upwards [normal_iff hp] with ω hn
  by_cases hω : location G ω ∈ facet G p <;> by_cases hS : location G ω ∈ S <;>
    simp [hn,hω,hS,bit,indicator]

end Planar.PJ
