import XRBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XR
open Dimension ND Ref BP BL PR LB LB.Patch
variable {A : Set KG.E} {S : KG.Profile A}
  {s c u t γ η L r B D d β H ρ α δ v p : ℝ} {F : Set E}
  {z x : E} {f : ℝ → E} {m : ℝ → ℝ} {Q : ℝ → Set ℝ} {U V : ℝ → ℝ}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

theorem model_meas (hA : IsCompact A) (γ η : ℝ) :
    MeasurableSet {q : ℝ × E | q.2 ∈ model A γ η q.1} := by
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let W : Set ((ℝ × E) × A) := {q |
    LB.Patch.splitE q.1.2 - (q.1.1-γ*η) • (q.2 : KG.E) ∈ PX.vertical γ}
  have hf : Continuous (LB.Patch.splitE : E → KG.E) :=
    (LB.proj 0).prodMk (LB.proj 1)
  have hs : IsClosed W := (isClosed_singleton.prod isClosed_Icc).preimage
    ((hf.comp (continuous_snd.comp continuous_fst)).sub
      (((continuous_fst.comp continuous_fst).sub continuous_const).smul
        (continuous_subtype_val.comp continuous_snd)))
  have he : {q : ℝ × E | q.2 ∈ model A γ η q.1} =
      {q : ℝ × E | 0 ≤ q.1-γ*η} ∩ Prod.fst '' W := by
    ext q
    constructor
    · rintro ⟨ht,_,⟨a,ha,rfl⟩,b,hb,h⟩
      refine ⟨ht,(q,⟨a,ha⟩),?_,rfl⟩
      change LB.Patch.splitE q.2 - (q.1-γ*η) • a ∈ PX.vertical γ
      rw [← h,add_sub_cancel_left]
      exact hb
    rintro ⟨ht,⟨q,a⟩,ha,rfl⟩
    exact ⟨ht,_,⟨a,a.property,rfl⟩,_,ha,add_sub_cancel _ _⟩
  rw [he]
  exact ((isClosed_le continuous_const (continuous_fst.sub continuous_const)).inter
    (isClosedMap_fst_of_compactSpace W hs)).measurableSet

theorem loss_meas (hA : IsCompact A) (hF : IsCompact F) (hm : Measurable m)
    (s γ η : ℝ) (z : E) :
    Measurable (fun q : ℝ × E => loss s (m q.1) A γ η z F q.1 q.2) := by
  let W := {q : ℝ × E | γ • z + T s q.1 • q.2 ∈ model A γ η (T s q.1)}
  have ha : MeasurableSet W := (model_meas hA γ η).preimage
    (show Measurable (fun q : ℝ × E => (T s q.1,γ • z + T s q.1 • q.2)) by
      have h := (T_continuous s).measurable
      fun_prop)
  have hb : Measurable (fun q : ℝ × E =>
      (model A γ η (T s q.1)).indicator (fun _ => (1:ℝ)) (γ • z + T s q.1 • q.2)) :=
    measurable_const.indicator ha
  have hn : Measurable (fun q : ℝ × E => F.indicator (fun _ => (1:ℝ)) q.2) :=
    (measurable_const.indicator hF.measurableSet).comp measurable_snd
  have ht : Measurable (fun q : ℝ × E => T s q.1) := (T_continuous s).measurable.comp measurable_fst
  exact (((pdf_meas s).comp measurable_fst).mul (ht.div_const γ)).mul
    ((continuous_abs.measurable.comp (hb.sub hn)).sub ((hm.comp measurable_fst).mul (hb.sub hn)))

theorem loss_bounds (hg : 0 < γ) (hc : c ∈ Icc (-1:ℝ) 1) (s η : ℝ) (z : E) (F : Set E)
    (A : Set KG.E) (ht : 0 < t) (x : E) :
    0 ≤ loss s c A γ η z F t x ∧ loss s c A γ η z F t x ≤ (2/γ)*(pdf s t*T s t) := by
  have hu := mul_nonneg (pdf_nn s ht) (div_nonneg (T_pos s ht).le hg.le)
  refine ⟨mul_nonneg hu (charge_nn hc _),?_⟩
  unfold loss
  rw [show (2/γ)*(pdf s t*T s t) = pdf s t * (T s t/γ) * 2 by ring]
  refine mul_le_mul_of_nonneg_left ((charge_le hc _).trans ?_) hu
  simp only [indicator]
  split_ifs <;> norm_num

end Planar.XR
