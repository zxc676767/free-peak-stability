import OPMonotone
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {Y : Space n → Space n} {S : Set (Space n)} {t : ℝ}
  {P : Space n → Dual n}


theorem map_limit {F : ℕ → Space n → Space n} {f : Space n → Space n}
    {μ ν : Measure (Space n)} [Measure.OuterRegular ν]
    (hf : Measurable f) (hF : ∀ j, Measurable (F j))
    (h : ∀ j, μ.map (F j) ≤ ν) (ht : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (f x))) :
    μ.map f ≤ ν := by
  rw [Measure.le_iff]
  intro T _
  rw [T.measure_eq_iInf_isOpen ν]
  refine le_iInf fun U => le_iInf fun hu => le_iInf fun ho => (measure_mono hu).trans ?_
  rw [Measure.map_apply hf ho.measurableSet]
  let G := fun k => {x | ∀ j≥k, F j x∈U}
  have hm : Monotone G := fun _ _ h _ hx j hj => hx j (h.trans hj)
  have he : f ⁻¹' U ≤ᵐ[μ] ⋃ k, G k := by
    filter_upwards [ht] with x hx
    intro hxu
    exact mem_iUnion.mpr (eventually_atTop.mp (hx.eventually (ho.mem_nhds hxu)))
  refine (measure_mono_ae he).trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun k => ?_
  have h₁ := h k U
  rw [Measure.map_apply (hF k) ho.measurableSet] at h₁
  exact (measure_mono (show G k ⊆ (F k) ⁻¹' U from fun _ hx => hx k le_rfl)).trans h₁

variable {Z : ℕ → Space n → Space n} {J : ℕ → Space n → Dual n}

theorem limit_bound (hs : MeasurableSet S) (hY : Measurable Y)
    (hZ : ∀ j, Select S (J j) (Z j))
    (hl : ∀ᵐ x ∂volume.restrict S, Tendsto (fun j => Z j x) atTop (𝓝 (Y x)))
    (ht : 0≤t) (ht' : t<1) :
    (volume.restrict S).map (flow Y t) ≤ ENNReal.ofReal (((1-t)^n)⁻¹) • volume := by
  haveI : Measure.OuterRegular
      (ENNReal.ofReal (((1-t)^n)⁻¹) • (volume : Measure (Space n))) :=
    Measure.OuterRegular.smul volume ENNReal.ofReal_ne_top
  refine map_limit (flow_meas hY t) (fun j => flow_meas (hZ j).meas t)
    (fun j => (hZ j).bound hs ht ht') ?_
  filter_upwards [hl] with x hx
  exact (tendsto_const_nhds (x:=x)).add (tendsto_const_nhds.smul (hx.sub_const x))

/-- Any a.e. limit of monotone finite selections admits a straight
interpolation plan up to every fixed time strictly below one. -/
theorem limit_plan (hs : MeasurableSet S) (hY : Measurable Y)
    (hZ : ∀ j, Select S (J j) (Z j))
    (hl : ∀ᵐ x ∂volume.restrict S, Tendsto (fun j => Z j x) atTop (𝓝 (Y x)))
    (ht : 0≤t) (ht' : t<1) {H : Set (Space n)} (hm : MeasurableSet H)
    (hh : ∀ s∈Icc (0:ℝ) t, ∀ᵐ x ∂volume.restrict S, flow Y s x ∈ H) :
    Plan (volume.restrict S)
      (ENNReal.ofReal (((1-t)^n)⁻¹) • volume.restrict H)
      id (flow Y t) := by
  have he (u) : atTime id (flow Y t) u = flow Y (u*t) := by
    funext x
    simp only [atTime,flow,line,id_eq,add_sub_cancel_left,smul_smul]
  refine ⟨fun u => by rw [he];exact flow_meas hY _,?_⟩
  intro u hu
  rw [he]
  have h₁ : 0 ≤ u*t := mul_nonneg hu.1 ht
  have h₂ : u*t≤t := mul_le_of_le_one_left ht hu.2
  have h₃ := limit_bound hs hY hZ hl h₁ (h₂.trans_lt ht')
  have h₄ := ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos (sub_pos.mpr ht') n)
    (pow_le_pow_left₀ (sub_nonneg.mpr ht'.le) (sub_le_sub_left h₂ 1) n))
  rw [Measure.le_iff]
  intro U hU
  have h₅ := h₃ (U ∩ H)
  rw [Measure.map_apply (flow_meas hY _) (hU.inter hm),Measure.smul_apply,smul_eq_mul] at h₅
  rw [Measure.map_apply (flow_meas hY _) hU,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hU]
  refine (measure_mono_ae ?_).trans (h₅.trans (mul_le_mul_of_nonneg_right h₄ (zero_le _)))
  filter_upwards [hh _ ⟨h₁,h₂⟩] with x hx
  exact fun hu' => ⟨hu',hx⟩

end Planar.OP
