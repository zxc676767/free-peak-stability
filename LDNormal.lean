import LDSphere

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

/-- Projection of the compact graph of supporting planes makes every
    normal component measurable up to an angular null set. -/
theorem normal_meas (K : Profile μ) (x : E) :
    AEMeasurable (fun ω => normal K ω x) μ.toSphere := by
  apply NullMeasurable.aemeasurable
  change @Measurable (NullMeasurableSpace (sphere (0:E) 1) μ.toSphere) ℝ _ _
    (fun ω => normal K ω x)
  apply measurable_of_Iic
  intro c
  let B := bodyPolar K.body ∩ {p : E →L[ℝ] ℝ | p x ≤ c}
  have hb : IsCompact B := (bodyPolar_compact K.hi).inter_right
    (isClosed_le (ContinuousLinearMap.apply ℝ ℝ x).continuous continuous_const)
  let C := (univ ×ˢ B) ∩
    {p : S × (E →L[ℝ] ℝ) | rep K p.1 * p.2 p.1.1 = 1}
  have hc : IsCompact C := by
    apply (isCompact_univ.prod hb).inter_right
    apply isClosed_eq _ continuous_const
    exact ((rep_cont K).comp continuous_fst).mul
      (continuous_snd.clm_apply (continuous_subtype_val.comp continuous_fst))
  refine ⟨Prod.fst '' C,(hc.image continuous_fst).measurableSet,?_⟩
  filter_upwards [normal_ae K,rep_ae K] with ω hw hr
  apply propext
  constructor
  · intro h
    exact ⟨(ω,normal K ω),⟨⟨mem_univ _,hw.1.1,h⟩,by
      change rep K ω * normal K ω ω.1 = 1
      rw [←hr,hw.1.2]⟩,rfl⟩
  rintro ⟨⟨y,p⟩,⟨⟨_,hp,h⟩,he⟩,rfl⟩
  have hz := hw.2 p ⟨hp,by rw [hr];exact he⟩
  exact hz ▸ h

variable {K : Profile μ} {G : ℕ → Profile μ}
omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem close_radial (h : closeTo K G) :
    ∀ᵐ ω ∂μ.toSphere, Tendsto (fun j => (G j).r ω) atTop (𝓝 (K.r ω)) := by
  have he (n : ℕ) := eventually_atTop.1 (close_uniform h (1/((n:ℝ)+1)) (by positivity))
  choose u hu using he
  have hf : ∀ᵐ ω ∂μ.toSphere, ∀ n j : ℕ, u n ≤ j →
      |(G j).r ω-K.r ω| ≤ 1/((n:ℝ)+1) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun j => ?_
    by_cases hj : u n ≤ j
    · exact (hu n j hj).mono fun _ hw _ => hw
    exact Eventually.of_forall fun _ h' => (hj h').elim
  filter_upwards [hf] with ω hw
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).exists
  filter_upwards [eventually_ge_atTop (u n)] with j hj
  rw [Real.dist_eq]
  exact (hw n j hj).trans_lt hn

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem rad_meas (K : Profile μ) : AEMeasurable K.r μ.toSphere :=
  (rep_cont K).measurable.aemeasurable.congr (rep_ae K).symm

end Planar.LD

