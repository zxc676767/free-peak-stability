import OPPenalty
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}


theorem foot_bound (hk : PR.Solid K) (hs : MeasurableSet S)
    (hP : Measurable P) (h : ∀ x∈S, ∀ y∈S, 0≤(P x-P y) (x-y))
    (b : Space n) (ht : 0≤t) (ht' : t<1) :
    (volume.restrict S).map (flow (choice hk P b) t) ≤ ENNReal.ofReal (((1-t)^n)⁻¹) • volume := by
  obtain ⟨Z,hZ,hf,hu,he⟩ := approximants hk
  let Y := fun j x => Z j (P x,b,x)
  have hm (j) : Measurable (Y j) :=
    (hZ j).comp (hP.prodMk (measurable_const.prodMk measurable_id'))
  haveI : Measure.OuterRegular
      (ENNReal.ofReal (((1-t)^n)⁻¹) • (volume : Measure (Space n))) :=
    Measure.OuterRegular.smul volume ENNReal.ofReal_ne_top
  refine map_limit (flow_meas (choice_meas hk hP b) t) (fun j => flow_meas (hm j) t)
    (fun j => ?_) (Eventually.of_forall fun x => ?_)
  · obtain ⟨r,hr,h₁⟩ := he j
    have hi : InjOn (flow (Y j) t) S :=
      reward_injective ht ht' h (b:=b) hr (fun x y => h₁ _ _ _ (P y,b,y))
    have hg : (range (Y j)).Finite := (hf j).subset (by rintro _ ⟨x,rfl⟩;exact ⟨(P x,b,x),rfl⟩)
    rw [Measure.le_iff]
    intro U hU
    have hl := flow_meas (hm j) t
    rw [Measure.map_apply hl hU,Measure.restrict_apply (hl hU),Measure.smul_apply,smul_eq_mul]
    exact (compress ht' (hm j) hg ((hl hU).inter hs) (hi.mono inter_subset_right)).trans
      (mul_le_mul_of_nonneg_left (measure_mono (image_subset_iff.mpr inter_subset_left)) (zero_le _))
  exact (tendsto_const_nhds (x:=x)).add (tendsto_const_nhds.smul ((hu (P x) b x).sub_const x))

def domain (H : Set (Space n)) (t : ℝ) :=
  ENNReal.ofReal (((1-t)^n)⁻¹) • (volume.restrict H : Measure (Space n))

theorem foot_plan (hk : PR.Solid K) (hs : MeasurableSet S)
    (hP : Measurable P) (h : ∀ x∈S, ∀ y∈S, 0≤(P x-P y) (x-y))
    (b : Space n)
    (ht : 0≤t) (ht' : t<1) (hm : MeasurableSet H)
    (hh : ∀ s∈Icc (0:ℝ) t, ∀ᵐ x ∂volume.restrict S, flow (choice hk P b) s x ∈ H) :
    Plan (volume.restrict S) (domain H t) id (flow (choice hk P b) t) := by
  let Y := choice hk P b
  have hY := choice_meas hk hP b
  unfold domain
  have he (u) : atTime id (flow Y t) u = flow Y (u*t) := by
    funext x
    simp only [atTime,flow,line,id_eq,add_sub_cancel_left,smul_smul]
  change Plan _ _ id (flow Y t)
  refine ⟨fun u => by rw [he];exact flow_meas hY _,?_⟩
  intro u hu
  rw [he]
  have h₁ : 0 ≤ u*t := mul_nonneg hu.1 ht
  have h₂ : u*t≤t := mul_le_of_le_one_left ht hu.2
  have h₃ := foot_bound hk hs hP h b h₁ (h₂.trans_lt ht')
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
