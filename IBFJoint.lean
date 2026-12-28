import IBFMass
import IBFDensity
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IBF
open Dimension NP NJ KY LD
variable {n : ℕ} {A B K : Set (Space n)} {p x y : Space n}
  {a b t u : ℝ} {ℓ : Dual n} {ω : Dir n}

variable {D : Set (Dual n)}

theorem xi_range (hk : PR.Solid K) (h₀ : 0∈interior K) (p : Space n) (ω : Dir n) :
    xi K p ω ∈ Icc (0:ℝ) 1 := (gauge_cut hk (point_mem hk h₀ ω) p).1

theorem cdf_all (hn : 1<n) (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hp : p∈K) (hD : IsClosed D) (a : ℝ) :
    zeroMass K p (nu K 0 ⁻¹' D ∩ xi K p ⁻¹' Iic a) =
      zeroMass K p (nu K 0 ⁻¹' D) * radial n (Iic a) := by
  haveI := radial_probability hn
  rcases lt_or_ge a 0 with ha | ha
  · have he : xi K p ⁻¹' Iic a = ∅ := by
      refine eq_empty_of_forall_not_mem (fun ω h => ?_)
      exact (not_le_of_gt ha) ((xi_range hk h₀ p ω).1.trans h)
    have h' : Iic a =ᵐ[radial n] (∅ : Set ℝ) := by
      filter_upwards [radial_ae n] with x hx
      exact propext ⟨fun h => (not_le_of_gt (ha.trans hx.1) h).elim,fun h => h.elim⟩
    simp [he,measure_congr h']
  rcases le_total a 1 with hu | hu
  · rw [zero_cdf hn hk h₀ hp hD ⟨ha,hu⟩, radial_cdf hn ⟨ha,hu⟩]
  have he : xi K p ⁻¹' Iic a = univ := by
    exact eq_univ_of_forall (fun ω => (xi_range hk h₀ p ω).2.trans hu)
  have h' : Iic a =ᵐ[radial n] (univ : Set ℝ) := by
    filter_upwards [radial_ae n] with x hx
    exact propext ⟨fun _ => mem_univ x, fun _ => hx.2.le.trans hu⟩
  simp [he,measure_congr h']

private theorem prod_of_closed_Iic {μ : Measure (Dual n)} {ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ζ : Measure (Dual n × ℝ)}
    (h : ∀ D : Set (Dual n), IsClosed D → ∀ a : ℝ, ζ (D ×ˢ Iic a)=μ D*ν (Iic a)) :
    ζ = μ.prod ν := by
  symm
  refine Measure.prod_eq_generateFrom ?_ ?_ isPiSystem_isClosed isPiSystem_Iic ?_ ?_ ?_
  · rw [BorelSpace.measurable_eq (α := Dual n), borel_eq_generateFrom_isClosed]
  · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iic]
  · exact ⟨fun _ => univ,fun _ => isClosed_univ,fun _ => measure_lt_top _ _,
      eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨0,mem_univ x⟩)⟩
  · refine ⟨fun j => Iic (j:ℝ),fun j => ⟨(j:ℝ),rfl⟩,fun _ => measure_lt_top _ _,?_⟩
    refine eq_univ_of_forall fun a => ?_
    obtain ⟨j,hj⟩ := exists_nat_gt a
    exact mem_iUnion.mpr ⟨j,hj.le⟩
  rintro D hD _ ⟨a,rfl⟩
  exact h D hD a

/-- Joint distribution on the entire zero-support stratum. This is an equality
of measures, even for a nonpolyhedral body or a zero-mass stratum. -/
theorem joint (hn : 1<n) (hk : PR.Solid K) (h₀ : 0∈interior K) (hp : p∈K) :
    (zeroMass K p).map (fun ω => (nu K 0 ω,xi K p ω)) =
      ((zeroMass K p).map (nu K 0)).prod (radial n) := by
  haveI := radial_probability hn
  haveI := zero_finite (by omega : 0<n) hk h₀ p
  have hm := (OP.meas_nu hk h₀).mono' (zero_ac K p)
  have hj := hm.prodMk (xi_measurable hk h₀ hp).aemeasurable
  apply prod_of_closed_Iic
  intro D hD a
  rw [Measure.map_apply_of_aemeasurable hj (hD.measurableSet.prod measurableSet_Iic),
    Measure.map_apply_of_aemeasurable hm hD.measurableSet]
  exact cdf_all hn hk h₀ hp hD a


theorem joint_rectangle (hn : 1<n) (hk : PR.Solid K) (h₀ : 0∈interior K) (hp : p∈K)
    (hD : MeasurableSet D) {I : Set ℝ} (hI : MeasurableSet I) :
    zeroMass K p (nu K 0 ⁻¹' D ∩ xi K p ⁻¹' I) =
      zeroMass K p (nu K 0 ⁻¹' D) * radial n I := by
  haveI := radial_probability hn
  haveI := zero_finite (by omega : 0<n) hk h₀ p
  have hm := (OP.meas_nu hk h₀).mono' (zero_ac K p)
  have hj := hm.prodMk (xi_measurable hk h₀ hp).aemeasurable
  have he := congrArg (fun μ : Measure (Dual n × ℝ) => μ (D ×ˢ I)) (joint hn hk h₀ hp)
  simp only [Measure.map_apply_of_aemeasurable hj (hD.prod hI), Measure.prod_prod,
    Measure.map_apply_of_aemeasurable hm hD] at he
  exact he

/-- Conditional integration; the test may include any measurable nonnegative normal weight. -/
theorem joint_integral (hn : 1<n) (hk : PR.Solid K) (h₀ : 0∈interior K) (hp : p∈K)
    {F : Dual n × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, F (nu K 0 ω,xi K p ω) ∂zeroMass K p) =
      ∫⁻ ω, ∫⁻ x, F (nu K 0 ω,x) ∂radial n ∂zeroMass K p := by
  haveI := radial_probability hn
  haveI := zero_finite (by omega : 0<n) hk h₀ p
  have hm := (OP.meas_nu hk h₀).mono' (zero_ac K p)
  have hj := hm.prodMk (xi_measurable hk h₀ hp).aemeasurable
  rw [← lintegral_map' hF.aemeasurable hj, joint hn hk h₀ hp,
    lintegral_prod _ hF.aemeasurable,lintegral_map' _ hm]
  exact hF.lintegral_prod_right'.aemeasurable
end Planar.IBF
