import FPBase
import KDIntegrated
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.LJ
open Dimension
variable {n : ℕ} {t : ℝ}

structure Base (n : ℕ) where
  carrier : Set (Space n)
  cp : IsCompact carrier
  cv : Convex ℝ carrier
  pos : 0 < volume.real carrier

variable {S : Base n}
def μ (S : Base n) : Measure (Space n) := (volume S.carrier)⁻¹ • volume.restrict S.carrier
abbrev π₂ (S : Base n) := (μ S).prod (μ S)
instance uniform (S : Base n) : IsProbabilityMeasure (μ S) :=
  ⟨by rw [μ,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel (ENNReal.toReal_pos_iff.mp S.pos).1.ne' S.cp.measure_lt_top.ne]⟩

theorem on_base (S : Base n) : ∀ᵐ x ∂μ S, x ∈ S.carrier :=
  Measure.ae_smul_measure (ae_restrict_mem S.cp.measurableSet) _

theorem on_pair (S : Base n) : ∀ᵐ p ∂π₂ S, p.1 ∈ S.carrier ∧ p.2 ∈ S.carrier :=
  (Measure.quasiMeasurePreserving_fst.ae (on_base S)).and
    (Measure.quasiMeasurePreserving_snd.ae (on_base S))

abbrev blend (t : ℝ) (p : Space n × Space n) := (1-t) • p.1 + t • p.2

theorem blend_measurable (t : ℝ) : Measurable (blend (n:=n) t) := by unfold blend; fun_prop

theorem blend_mem (ht : t ∈ KD.I) {x y : Space n}
    (hx : x ∈ S.carrier) (hy : y ∈ S.carrier) :
    (1-t) • x+t • y ∈ S.carrier :=
  S.cv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem map_swap (S : Base n) (t : ℝ) :
    (π₂ S).map (blend (1-t)) = (π₂ S).map (blend t) := by
  have h : blend (n:=n) (1-t) = blend t ∘ Prod.swap := by
    funext x
    simp [blend,add_comm]
  rw [h,← Measure.map_map (blend_measurable _) measurable_swap,π₂,Measure.prod_swap]

theorem section_bound (ht : t ∈ KD.I)
    (hs : t < 1) {y : Space n} (hy : y ∈ S.carrier)
    {T : Set (Space n)} (hT : MeasurableSet T) :
    μ S ((fun x => (1-t) • x+t • y) ⁻¹' T) ≤ ENNReal.ofReal (((1-t)^n)⁻¹) * μ S T := by
  have hp := sub_pos.mpr hs
  have hm : Measurable (fun x : Space n => (1-t) • x+t • y) := by fun_prop
  simp only [μ,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hm hT),Measure.restrict_apply hT]
  rw [mul_left_comm (ENNReal.ofReal _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let A := (fun u => u+t • y) ⁻¹' (T ∩ S.carrier)
  have sub : ((fun x => (1-t) • x+t • y) ⁻¹' T) ∩ S.carrier ⊆
      (fun x => (1-t) • x) ⁻¹' A := fun _ hx => ⟨hx.1,blend_mem ht hx.2 hy⟩
  refine (measure_mono sub).trans_eq ?_
  rw [Measure.addHaar_preimage_smul _ hp.ne']
  unfold A
  rw [measure_preimage_add_right]
  simp [Space,finrank_euclideanSpace,abs_of_pos (inv_pos.mpr (pow_pos hp n))]
end Planar.LJ
