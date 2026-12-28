import IBFScaling
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IBF
open Dimension NP NJ KY LD
variable {n : ℕ} {A B K : Set (Space n)} {p x y : Space n}
  {a b t u : ℝ} {ℓ : Dual n} {ω : Dir n}

theorem zero_eq (hk : PR.Solid K) (h₀ : 0∈interior K) (p : Space n) :
    zeroMass K p = (weight K).restrict {ω | nu K 0 ω p = 1} := by
  apply Measure.restrict_congr_set
  apply Eventually.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr
    (withDensity_absolutelyContinuous _ _))
  filter_upwards [patch_ae hk h₀ p univ] with ω hu
  exact propext (hu.trans (and_iff_right (mem_univ _)))

/-- The exact radial disintegration survives arbitrary nonnegative normal weights
and measurable relabellings of the normal. -/
theorem reweighted {E : Type*} [MeasurableSpace E]
    (hn : 1<n) (hk : PR.Solid K) (h₀ : 0∈interior K) (hp : p∈K)
    {w : Dual n → ℝ≥0∞} (hw : Measurable w) {L : Dual n → E} (hL : Measurable L) :
    ((zeroMass K p).withDensity (fun ω => w (nu K 0 ω))).map
      (fun ω => (L (nu K 0 ω),xi K p ω)) =
    (((zeroMass K p).withDensity (fun ω => w (nu K 0 ω))).map
      (fun ω => L (nu K 0 ω))).prod (radial n) := by
  haveI := radial_probability hn
  have hm := (OP.meas_nu hk h₀).mono' (zero_ac K p)
  have hw' : AEMeasurable (fun ω => w (nu K 0 ω)) (zeroMass K p) := hw.comp_aemeasurable hm
  have hL' : AEMeasurable (fun ω => L (nu K 0 ω)) (zeroMass K p) := hL.comp_aemeasurable hm
  have hj := hL'.prodMk (xi_measurable hk h₀ hp).aemeasurable
  have hac := withDensity_absolutelyContinuous (zeroMass K p) (fun ω => w (nu K 0 ω))
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hG : Measurable (fun z : E => ∫⁻ t, F (z,t) ∂radial n) := hF.lintegral_prod_right'
  rw [lintegral_map' hF.aemeasurable (hj.mono' hac),lintegral_prod _ hF.aemeasurable,
    lintegral_map' hG.aemeasurable (hL'.mono' hac)]
  have hjF : AEMeasurable (fun ω => F (L (nu K 0 ω),xi K p ω)) (zeroMass K p) :=
    hF.comp_aemeasurable hj
  have hjG : AEMeasurable (fun ω => ∫⁻ t, F (L (nu K 0 ω),t) ∂radial n) (zeroMass K p) :=
    hG.comp_aemeasurable hL'
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw' hjF,
    lintegral_withDensity_eq_lintegral_mul₀ hw' hjG]
  have he := joint_integral hn hk h₀ hp (F := fun z => w z.1 * F (L z.1,z.2))
    ((hw.comp measurable_fst).mul (hF.comp
      ((hL.comp measurable_fst).prodMk measurable_snd)))
  refine he.trans (lintegral_congr fun ω => ?_)
  exact lintegral_const_mul (μ:=radial n) (w (nu K 0 ω))
    (f:=fun t => F (L (nu K 0 ω),t)) (hF.comp (measurable_const.prodMk measurable_id))

/-- Surface weight defined in the radial chart: the cone weight times
the norm of the supporting functional. -/
def areaWeight (K : Set (Space n)) (p : Space n) : Measure (Dir n) :=
  (zeroMass K p).withDensity (fun ω => ENNReal.ofReal ‖nu K 0 ω‖)

def unit (m : Dual n) := ‖m‖⁻¹ • m

theorem area_joint (hn : 1<n) (hk : PR.Solid K) (h₀ : 0∈interior K) (hp : p∈K) :
    (areaWeight K p).map (fun ω => (unit (nu K 0 ω),xi K p ω)) =
      ((areaWeight K p).map (fun ω => unit (nu K 0 ω))).prod (radial n) :=
  reweighted hn hk h₀ hp (w:=fun m => ENNReal.ofReal ‖m‖)
    (by fun_prop) (L:=unit) (by unfold unit; fun_prop)


theorem zero_normal (hk : PR.Solid K) (h₀ : 0∈interior K) (p : Space n) :
    ∀ᵐ ω ∂zeroMass K p, nu K 0 ω p=1 ∧ nu K 0 ω ∈ bodyPolar K ∧ ‖unit (nu K 0 ω)‖=1 := by
  have he := ae_restrict_mem (μ:=weight K)
    ((patch_compact hk.compact h₀ isClosed_univ p).measurableSet.preimage
      (point_continuous hk h₀).measurable)
  have hf := (patch_ae hk h₀ p (bodyPolar K)).filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr (zero_ac K p))
  filter_upwards [he,hf] with ω hω h
  obtain ⟨hx,m,_,hm,hm',hx'⟩ := hω
  obtain ⟨hl,hp⟩ := h.mp ⟨hx,m,hm,hm,hm',hx'⟩
  have hne : nu K 0 ω ≠ 0 := by
    intro heq
    simp [heq] at hp
  exact ⟨hp,hl,(norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg (nu K 0 ω)))
    (nu K 0 ω)).trans (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne))⟩

theorem area_finite (hn : 0<n) (hk : PR.Solid K) (h₀ : 0∈interior K) (p : Space n) :
    IsFiniteMeasure (areaWeight K p) := by
  haveI := zero_finite hn hk h₀ p
  obtain ⟨R,hR⟩ := (bodyPolar_compact h₀).exists_bound_of_continuousOn
    (continuous_id : Continuous (id : Dual n → Dual n)).continuousOn
  have hm := (OP.meas_nu hk h₀).mono' (zero_ac K p)
  have hi : Integrable (nu K 0) (zeroMass K p) := by
    apply (integrable_const R).mono' hm.aestronglyMeasurable
    filter_upwards [zero_normal hk h₀ p] with ω hω
    exact hR _ hω.2.1
  exact isFiniteMeasure_withDensity_ofReal hi.norm.2

/-- The weighting of the radial variable used by the second boundary constraint. -/
def size (n : ℕ) (x : ℝ) := ENNReal.ofReal ((n : ℝ) / ((n:ℝ)-1) * x)

theorem size_measurable (n : ℕ) : Measurable (size n) := by
  unfold size
  fun_prop

theorem radial_size (hn : 1<n) :
    (radial n).withDensity (size n) = radial (n+1) := by
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  rw [radial,radial,← withDensity_mul _ (by fun_prop) (size_measurable n)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
  simp only [Pi.mul_apply,size,Nat.add_sub_cancel,
    show n+1-2=n-1 by omega, Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  rw [← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hn'.le) (pow_nonneg hx.1.le _))]
  congr 1
  have hv : x^(n-1) = x^(n-2)*x := by rw [← pow_succ, show n-2+1=n-1 by omega]
  rw [hv]
  have hne := (sub_pos.mpr hn').ne'
  field_simp
  ring

theorem size_joint {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {L : Ω → E} {X : Ω → ℝ}
    (hn : 1<n) (hL : AEMeasurable L μ) (hX : AEMeasurable X μ)
    (h : μ.map (fun ω => (L ω,X ω)) = (μ.map L).prod (radial n)) :
    (μ.withDensity (fun ω => size n (X ω))).map (fun ω => (L ω,X ω)) =
      (μ.map L).prod (radial (n+1)) := by
  haveI := radial_probability hn
  have hj := hL.prodMk hX
  have hs := size_measurable n
  have hw : AEMeasurable (fun ω => size n (X ω)) μ := hs.comp_aemeasurable hX
  have hw' : Measurable (fun z : E × ℝ => size n z.2) := hs.comp measurable_snd
  have hac := withDensity_absolutelyContinuous μ (fun ω => size n (X ω))
  rw [← radial_size hn,prod_withDensity_right hs,← h]
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have h' : AEMeasurable (fun ω => F (L ω,X ω)) μ := hF.comp_aemeasurable hj
  rw [lintegral_map' hF.aemeasurable (hj.mono' hac),
    lintegral_withDensity_eq_lintegral_mul₀ hw h',
    lintegral_withDensity_eq_lintegral_mul₀ hw'.aemeasurable hF.aemeasurable]
  simp only [Pi.mul_apply]
  exact (lintegral_map' (hw'.mul hF).aemeasurable hj).symm

theorem area_size_joint (hn : 1<n) (hk : PR.Solid K) (h₀ : 0∈interior K) (hp : p∈K) :
    ((areaWeight K p).withDensity (fun ω => size n (xi K p ω))).map
      (fun ω => (unit (nu K 0 ω),xi K p ω)) =
    ((areaWeight K p).map (fun ω => unit (nu K 0 ω))).prod (radial (n+1)) := by
  have hm := (OP.meas_nu hk h₀).mono' (zero_ac K p)
  have hu : Measurable (unit : Dual n → Dual n) := by unfold unit; fun_prop
  exact size_joint hn ((hu.comp_aemeasurable hm).mono'
    (withDensity_absolutelyContinuous _ _)) (xi_measurable hk h₀ hp).aemeasurable
    (area_joint hn hk h₀ hp)

end Planar.IBF
