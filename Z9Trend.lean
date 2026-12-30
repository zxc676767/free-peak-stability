import Z9Joint
import Z9Order
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology Classical
namespace Planar.Z9
open Z9S Z8L ND Dimension
set_option maxHeartbeats 1400000
variable {D P Q : Measure ℝ} {p q h k X : ℝ → ℝ} {a b m w t x y : ℝ}


structure Trend (D : Measure ℝ) (X p k : ℝ → ℝ) : Prop where
  mono : Monotone X
  nn : ∀ x, 0 ≤ p x
  supp : ∀ x, k x < 0 → 0 < p x
  ord : OrderedRatio p k
  ms : Measurable k
  ik : Integrable k D
  zk : (∫ x, k x ∂D) = 0
  ixk : Integrable (fun x => X x * k x) D

def negative (D : Measure ℝ) (X k : ℝ → ℝ) := (wt D (partN k)).map X
def positive (D : Measure ℝ) (X k : ℝ → ℝ) := (wt D (partP k)).map X
def mass (D : Measure ℝ) (k : ℝ → ℝ) := ∫ x, partN k x ∂D
def coupling (D : Measure ℝ) (X k : ℝ → ℝ) :=
  joint (negative D X k) (positive D X k) (mass D k)
namespace Trend
variable (H : Trend D X p k)
include H

theorem finiteN : IsFiniteMeasure (negative D X k) := by
  letI := wt_finite (part_i H.ik).2
  unfold negative; infer_instance
theorem finiteP : IsFiniteMeasure (positive D X k) := by
  letI := wt_finite (part_i H.ik).1
  unfold positive; infer_instance
theorem finite : IsFiniteMeasure (coupling D X k) := by
  letI := H.finiteN
  letI := H.finiteP
  unfold coupling; infer_instance
theorem massN : (negative D X k).real univ = mass D k := by
  rw [negative,map_measureReal_apply H.mono.measurable MeasurableSet.univ,preimage_univ,
    wt_mass (nms H.ms) nnn];rfl
theorem massP : (positive D X k).real univ = mass D k := by
  rw [positive,map_measureReal_apply H.mono.measurable MeasurableSet.univ,preimage_univ,
    wt_mass (pms H.ms) pnn,equal_mass H.ik H.zk];rfl
theorem total : (coupling D X k).real univ = mass D k := by
  letI := H.finiteN
  letI := H.finiteP
  exact joint_mass H.massN H.massP

theorem sep : ∃ r : ℝ, ∀ᵐ z ∂coupling D X k, z.1 ≤ r ∧ r ≤ z.2 := by
  obtain ⟨r,h₁,h₂⟩ := H.ord.cut H.nn H.supp H.mono H.ms H.ik H.zk
  refine ⟨r,joint_ae (f:=fun x => x ≤ r) (g:=fun x => r ≤ x) ?_ ?_⟩
  · exact (ae_map_iff H.mono.measurable.aemeasurable measurableSet_Iic).2 h₁
  exact (ae_map_iff H.mono.measurable.aemeasurable measurableSet_Ici).2 h₂

theorem left (hh : Measurable h) : (∫ z, h z.1 ∂coupling D X k) =
    ∫ x, h (X x)*partN k x ∂D := by
  letI := H.finiteN
  letI := H.finiteP
  rw [coupling,left_eq H.massN H.massP,negative,
    integral_map H.mono.measurable.aemeasurable hh.aestronglyMeasurable,
    wt_int (nms H.ms) nnn]

theorem right (hh : Measurable h) : (∫ z, h z.2 ∂coupling D X k) =
    ∫ x, h (X x)*partP k x ∂D := by
  letI := H.finiteN
  letI := H.finiteP
  rw [coupling,right_eq H.massN H.massP,positive,
    integral_map H.mono.measurable.aemeasurable hh.aestronglyMeasurable,
    wt_int (pms H.ms) pnn]

theorem bound_int (hh : Measurable h) (hb : Bounded h) :
    Integrable (fun x => h (X x)*k x) D := by
  apply H.ik.bdd_mul (hh.comp H.mono.measurable).aestronglyMeasurable
  obtain ⟨C,hc⟩ := hb
  exact ⟨C,fun x => by simpa only [Real.norm_eq_abs] using hc (X x)⟩

theorem act (hh : Measurable h) (hb : Bounded h) :
    (∫ z, h z.2-h z.1 ∂coupling D X k) = ∫ x, h (X x)*k x ∂D := by
  letI := H.finite
  rw [integral_sub (bounded_int _ measurable_snd hh hb)
    (bounded_int _ measurable_fst hh hb),H.right hh,H.left hh]
  exact part_integral H.ms (hh.comp H.mono.measurable) (H.bound_int hh hb)

theorem coordinates :
    Integrable Prod.fst (coupling D X k) ∧ Integrable Prod.snd (coupling D X k) := by
  letI := H.finiteN
  letI := H.finiteP
  have hi := part_mul H.ms H.mono.measurable H.ixk
  constructor
  · apply left_int (X:=id)
    rw [negative,integrable_map_measure measurable_id.aestronglyMeasurable
      H.mono.measurable.aemeasurable,wt_iff (nms H.ms) nnn]
    exact hi.2
  apply right_int (X:=id)
  rw [positive,integrable_map_measure measurable_id.aestronglyMeasurable
    H.mono.measurable.aemeasurable,wt_iff (pms H.ms) pnn]
  exact hi.1

theorem first :
    (∫ z, z.2 ∂coupling D X k)-(∫ z, z.1 ∂coupling D X k) = ∫ x, X x*k x ∂D := by
  simpa only [id_eq] using ((congrArg₂ (· - ·) (H.right measurable_id)
    (H.left measurable_id)).trans (part_integral H.ms H.mono.measurable H.ixk))

theorem ordered (ip : Integrable p D) (hp : ∫ x, p x ∂D = 1)
    (ix : Integrable (fun x => X x*p x) D) (hx : ∫ x, X x*p x ∂D = 0)
    (he : (∫ x, X x*k x ∂D) = a) : Ordered (coupling D X k) Prod.fst Prod.snd a := by
  obtain ⟨i,j⟩ := H.coordinates
  refine ⟨i,j,?_,?_,H.first.trans he,H.sep⟩
  · have hr := (H.ord.negative H.nn).cov H.mono (part_i H.ik).2 ip
      (part_mul H.ms H.mono.measurable H.ixk).2 ix
    rw [hp,hx,mul_zero,mul_one] at hr
    exact (H.left measurable_id).trans_le hr
  have hr := (H.ord.positive H.nn).cov H.mono ip (part_i H.ik).1 ix
    (part_mul H.ms H.mono.measurable H.ixk).1
  rw [hp,hx,zero_mul,one_mul] at hr
  exact hr.trans_eq (H.right measurable_id).symm

end Trend
end Planar.Z9
