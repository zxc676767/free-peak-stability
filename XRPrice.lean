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

structure Shadow (s c p : ℝ) (m : ℝ → ℝ) : Prop where
  meas : Measurable m
  bound : ∀ t, m t ∈ Icc (-1:ℝ) 1
  affine : ∀ d l, Integrable (fun t => pdf s t*((m t-c)*(d-T s t*l))) pos ∧
    (∫ t, pdf s t*((m t-c)*(d-T s t*l)) ∂pos) = p*d

theorem shadow (hs : 0<1+2*s) (h : FG.QuantileData (ν s) (Z s) Q U)
    (hc : c ∈ Icc (-1:ℝ) 1) :
    ∃ m, Shadow s c (U c) m := by
  letI := ν_prob hs
  let m := fun t => c + LB.tilt (Q c) c t
  have hM := h.meas c hc
  refine ⟨m,measurable_const.add ((measurable_const.mul
    (measurable_const.indicator hM)).sub measurable_const),?_,?_⟩
  · intro t
    by_cases ht : t∈Q c
    · simp [m,tilt_on ht]
    simp [m,tilt_off ht]
  intro d l
  let a := l/((1+2*s)/2)
  have he (t : ℝ) : (m t-c)*(d-T s t*l) = LB.tilt (Q c) c t * (d-a*Z s t) := by
    rw [show m t-c = LB.tilt (Q c) c t by unfold m;ring,Z]
    unfold a
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity),mul_comm l]
  simp_rw [he]
  refine ⟨ν_integrable.mp (tilt_mul_int hM c
    ((integrable_const (μ:=ν s) d).sub (h.int.const_mul a))),?_⟩
  exact (ν_integral (s:=s) (fun t => LB.tilt (Q c) c t * (d-a*Z s t))).symm.trans
    (tilt_affine h hc d a)

theorem fee_shadow (hs : 0<1+2*s) (hm : Shadow s c p m) (d l : ℝ) :
    Integrable (fun t => pdf s t*charge (m t) (d-T s t*l)) pos ∧
    (∫ t, pdf s t*charge (m t) (d-T s t*l) ∂pos) = fee s c d l-p*d := by
  have he (t : ℝ) : pdf s t*charge (m t) (d-T s t*l) =
      pdf s t*charge c (d-T s t*l)-pdf s t*((m t-c)*(d-T s t*l)) := by
    unfold charge
    ring
  simp_rw [he]
  have hi := fee_int hs c d l
  have hj := (hm.affine d l).1
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,(hm.affine d l).2,fee]

end Planar.XR
