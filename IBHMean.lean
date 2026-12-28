import IBHWhole
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IBH
open Dimension NP YH IDB
variable {n : ℕ} {K : Set (Space n)} {p : Space n} {s : ℝ}
  {r b v : Dual n → ℝ}

open NJ IBF

theorem radial_mean (hn : 1<n) :
    (∫ x, IDB.slope n x ∂IBF.radial n) = 1 := by
  have hm : Measurable (fun x => ENNReal.ofReal (den n x)) := by
    unfold den
    fun_prop
  have he : IBF.radial n = ((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity
      (fun x => ENNReal.ofReal (den n x)) := by
    simp only [IBF.radial,den,Nat.cast_sub (by omega : 1≤n),Nat.cast_one,
      restrict_Ioo_eq_restrict_Ioc]
  rw [he,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine Eq.trans ?_ (moment hn)
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp only [ENNReal.toReal_ofReal (strict_den hn hx.1).le,smul_eq_mul]

def tilted (K : Set (Space n)) (p : Space n) (v : Dual n → ℝ) (ω : Dir n) :=
  IDB.slope n (IBF.xi K p ω) * v (nu K 0 ω)

theorem zero_mean (hn : 1<n) (hk : PR.Solid K) (hi : 0∈interior K) (hp : p∈K)
    (hv : Integrable v ((zeroMass K p).map (nu K 0))) :
    Integrable (tilted K p v) (zeroMass K p) ∧
    (∫ ω, tilted K p v ω ∂zeroMass K p) = ∫ ω, v (nu K 0 ω) ∂zeroMass K p := by
  haveI := zero_finite (by omega : 0<n) hk hi p
  haveI := radial_probability hn
  have hm := (OP.meas_nu hk hi).mono' (zero_ac K p)
  have hj := hm.prodMk (xi_measurable hk hi hp).aemeasurable
  let F := fun z : Dual n × ℝ => IDB.slope n z.2 * v z.1
  have hf : Integrable F (((zeroMass K p).map (nu K 0)).prod (IBF.radial n)) := by
    simpa only [F,mul_comm] using hv.mul_prod (slope_int hn)
  have hf' := hf
  rw [← joint hn hk hi hp] at hf'
  refine ⟨hf'.comp_aemeasurable hj,(integral_map hj hf'.1).symm.trans ?_⟩
  rw [joint hn hk hi hp,integral_prod _ hf,← integral_map hm hv.1]
  apply integral_congr_ae
  filter_upwards with m
  simp only [F,integral_mul_const,radial_mean hn,one_mul]

theorem whole_mean (hn : 1<n) (hk : PR.Solid K) (hi : 0∈interior K) (hp : p∈K)
    (hv : Integrable v ((IBF.weight K).map (nu K 0)))
    (ho : ∀ᵐ m ∂(IBF.weight K).map (nu K 0), m p ≠ 1 → v m=0) :
    Integrable (tilted K p v) (IBF.weight K) ∧
    (∫ ω, tilted K p v ω ∂IBF.weight K) = ∫ ω, v (nu K 0 ω) ∂IBF.weight K := by
  have hm := (OP.meas_nu hk hi).mono' (weight_ac K)
  obtain ⟨hf,he⟩ := zero_mean hn hk hi hp (hv.mono_measure (normal_le hk hi p))
  let S := point K ⁻¹' patch K p univ
  have hz : MeasurableSet S := (patch_compact hk.compact hi isClosed_univ p).measurableSet.preimage
    (point_continuous hk hi).measurable
  have hd : zeroMass K p + (IBF.weight K).restrict Sᶜ = IBF.weight K :=
    Measure.restrict_add_restrict_compl hz
  have hh := (patch_ae hk hi p univ).filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr (weight_ac K))
  have hf' : tilted K p v =ᵐ[(IBF.weight K).restrict Sᶜ] (fun ω => v (nu K 0 ω)) := by
    filter_upwards [ae_restrict_mem hz.compl,ae_restrict_of_ae hh,
      ae_restrict_of_ae (ae_of_ae_map hm ho)] with ω hω ht h
    have hne : nu K 0 ω p ≠ 1 := fun heq => hω (ht.mpr ⟨mem_univ _,heq⟩)
    simp only [tilted,h hne,mul_zero]
  have hg : Integrable (fun ω => v (nu K 0 ω)) (IBF.weight K) := hv.comp_aemeasurable hm
  have hg' : Integrable (fun ω => v (nu K 0 ω)) ((IBF.weight K).restrict Sᶜ) := hg.integrableOn
  have hg₀ : Integrable (fun ω => v (nu K 0 ω)) (zeroMass K p) := hg.integrableOn
  have ha := hg'.congr hf'.symm
  refine ⟨hd ▸ hf.add_measure ha,?_⟩
  rw [← hd,integral_add_measure hf ha,integral_add_measure hg₀ hg',he,
    integral_congr_ae hf']

end Planar.IBH
