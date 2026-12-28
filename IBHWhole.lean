import IBHZero
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IBH
open Dimension NP YH IDB
variable {n : ℕ} {K : Set (Space n)} {p : Space n} {s : ℝ}
  {r b v : Dual n → ℝ}

open NJ IBF

theorem weight_ac (K : Set (Space n)) : weight K ≪ σ n :=
  withDensity_absolutelyContinuous _ _

theorem normal_le (hk : PR.Solid K) (hi : 0∈interior K) (p : Space n) :
    (zeroMass K p).map (nu K 0) ≤ (weight K).map (nu K 0) := by
  have hm := (OP.meas_nu hk hi).mono' (weight_ac K)
  apply Measure.le_iff.mpr
  intro A hA
  rw [zeroMass,Measure.map_apply_of_aemeasurable hm.restrict hA,Measure.map_apply_of_aemeasurable hm hA]
  exact Measure.restrict_le_self _

theorem off_agree (hn : 1<n) (hk : PR.Solid K) (hi : 0∈interior K) (p : Space n)
    (ho : ∀ᵐ m ∂(weight K).map (nu K 0), m p ≠ 1 → v m=0) :
    angular K p s r b v =ᵐ[(weight K).restrict (point K ⁻¹' patch K p univ)ᶜ]
      normalCost K s r b v := by
  have hm := (OP.meas_nu hk hi).mono' (weight_ac K)
  have he := (patch_ae hk hi p univ).filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr (weight_ac K))
  have hz := ((patch_compact hk.compact hi isClosed_univ p).measurableSet.preimage
      (point_continuous hk hi).measurable).compl
  filter_upwards [ae_restrict_mem hz,ae_restrict_of_ae he,
      ae_restrict_of_ae (ae_of_ae_map hm ho)] with ω hω ht hv
  have hne : nu K 0 ω p ≠ 1 := fun h => hω (ht.mpr ⟨mem_univ _,h⟩)
  simp only [angular,test,normalCost,hv hne,mul_zero,add_zero,const_cost hn,cutCost,zero_mul]

theorem whole_law (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hk : PR.Solid K) (hi : 0∈interior K)
    (hp : p∈K) (hr : Integrable r ((weight K).map (nu K 0)))
    (hb : Integrable b ((weight K).map (nu K 0))) (hv : Integrable v ((weight K).map (nu K 0)))
    (ho : ∀ᵐ m ∂(weight K).map (nu K 0), m p ≠ 1 → v m=0) :
    Integrable (angular K p s r b v) (weight K) ∧
    Integrable (normalCost K s r b v) (weight K) ∧
    (∫ ω, angular K p s r b v ω ∂weight K) = ∫ ω, normalCost K s r b v ω ∂weight K := by
  have hm := (OP.meas_nu hk hi).mono' (weight_ac K)
  have hle := normal_le hk hi p
  obtain ⟨hf,hg,he⟩ := zero_law hn hs hk hi hp (hr.mono_measure hle)
    (hb.mono_measure hle) (hv.mono_measure hle)
  have hc : Integrable (normalCost K s r b v) (weight K) :=
    (cost_int hn hs hr hb hv).comp_aemeasurable hm
  let S := point K ⁻¹' patch K p univ
  have hz : MeasurableSet S := (patch_compact hk.compact hi isClosed_univ p).measurableSet.preimage
    (point_continuous hk hi).measurable
  have hd : zeroMass K p + (weight K).restrict Sᶜ = weight K :=
    Measure.restrict_add_restrict_compl hz
  have hf' := off_agree (s:=s) (r:=r) (b:=b) hn hk hi p ho
  have hg' : Integrable (normalCost K s r b v) ((weight K).restrict Sᶜ) := hc.integrableOn
  have ha := hg'.congr hf'.symm
  refine ⟨hd ▸ hf.add_measure ha,hc,?_⟩
  rw [← hd,integral_add_measure hf ha,integral_add_measure hg hg',he,integral_congr_ae hf']

theorem whole_cost (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hk : PR.Solid K) (hi : 0∈interior K)
    (hp : p∈K) (hr : Integrable r ((weight K).map (nu K 0)))
    (hb : Integrable b ((weight K).map (nu K 0))) (hv : Integrable v ((weight K).map (nu K 0)))
    (ho : ∀ᵐ m ∂(weight K).map (nu K 0), m p ≠ 1 → v m=0) :
    (∫ ω, fee n s (r (nu K 0 ω)) (b (nu K 0 ω) + IDB.slope n (IBF.xi K p ω) *
      v (nu K 0 ω) - q n s * r (nu K 0 ω)) ∂weight K) =
    ∫ ω, cost n s 0 (r (nu K 0 ω)) (b (nu K 0 ω)) (v (nu K 0 ω)) ∂weight K :=
  (whole_law hn hs hk hi hp hr hb hv ho).2.2


theorem weight_integral (hn : 0<n) (hk : PR.Solid K) (hi : 0∈interior K) (F : Dir n → ℝ) :
    (∫ ω, F ω ∂weight K) = ∫ ω, OP.power K ω * F ω ∂σ n := by
  have hm := (OP.power_mass hn hk hi).1.aemeasurable.ennreal_ofReal
  rw [IBF.weight,integral_withDensity_eq_integral_toReal_smul₀ hm
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with ω
  have hp : 0 ≤ OP.power K ω := pow_nonneg (inv_nonneg.mpr (gauge_nonneg _)) _
  rw [ENNReal.toReal_ofReal hp,smul_eq_mul]

end Planar.IBH
