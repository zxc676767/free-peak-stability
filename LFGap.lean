import LFHeight

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB.Patch
open Dimension ND Ref BP BL PR
variable {s c u t γ η L r B D d β H ρ α δ v : ℝ} {F : Set E} {p : ℝ → E}
  {z x : E} {i : Face}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

def gapAt (u : ℝ) (F : Set E) (γ η : ℝ) (z : E) (p : ℝ → E) (r t h : ℝ) :=
  (model u γ η t).indicator (fun _ => (1:ℝ)) (γ • z + t • r • p h) -
    F.indicator (fun _ => (1:ℝ)) (r • p h)

theorem gap_eq (hF : IsCompact F) (u γ : ℝ) (hp : Continuous p)
    (η : ℝ) (z : E) (L r t : ℝ) :
    IntegrableOn (gapAt u F γ η z p r t) (Icc (-L) L) ∧
    (∫ h in Icc (-L) L, gapAt u F γ η z p r t h) = volume.real (input u γ η z p L r t) - area F p L r := by
  let A := {h | γ • z + t • r • p h ∈ model u γ η t}
  let C := {h | r • p h ∈ F}
  have ha : MeasurableSet A := (model_meas u γ η).preimage
    (show Measurable (fun h => (t,γ • z + t • r • p h)) by fun_prop)
  have hc : MeasurableSet C := hF.measurableSet.preimage (by fun_prop)
  have hi : Integrable (fun _ => (1:ℝ)) (volume.restrict (Icc (-L) L)) := integrable_const _
  have he : gapAt u F γ η z p r t = fun h =>
      A.indicator (fun _ => (1:ℝ)) h - C.indicator (fun _ => (1:ℝ)) h := rfl
  rw [he]
  refine ⟨(hi.indicator ha).sub (hi.indicator hc),?_⟩
  rw [integral_sub (hi.indicator ha) (hi.indicator hc),setIntegral_indicator ha,
    setIntegral_indicator hc,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one]
  simp only [A,C,smul_smul,mul_comm t r,input,window,area]


theorem regular (S : Strip u i p L L) (M : Bounded u B η z)
    (hg : 0 < γ) (hr : r ∈ Ioc (0:ℝ) 1) (ht : 0 < t) (he0 : r * base i = base i)
    (hF : IsCompact F) (hcut : B*γ ≤ L*(r*t)) :
    r * (t/γ) * (∫ h in Icc (-L) L, gapAt u F γ η z p r t h) =
      rate u i η z-t*slope F p L γ r := by
  have hx := (exact_window S M hg hr ht he0 hcut).2
  rw [(gap_eq hF u γ S.continuous η z L r t).2,hx,slope]
  have hr' := hr.1
  field_simp
  ring

theorem big_cut (S : Strip u i p L L) (M : Bounded u B η z)
    (hg : 0 < γ) (hr : r ∈ Ioc (0:ℝ) 1) (ht : 0 < t) (he0 : r * base i = base i)
    (hF : IsCompact F) (hcut : B*γ ≤ L*(r*T s t)) (c : ℝ) :
    pdf s t * charge c (rate u i η z-T s t*slope F p L γ r) ≤
      r * (∫ h in Icc (-L) L, loss s c u γ η z F t (r • p h)) := by
  let f := gapAt u F γ η z p r (T s t)
  have hi := (gap_eq hF u γ S.continuous η z L r (T s t)).1
  have ha : charge c (∫ h in Icc (-L) L, f h) ≤ ∫ h in Icc (-L) L, charge c (f h) := by
    unfold charge f
    rw [integral_sub hi.abs (hi.const_mul _),integral_const_mul]
    exact sub_le_sub abs_integral_le_integral_abs le_rfl
  have hh (x : ℝ) : charge c (r*(T s t/γ)*x) = r*(T s t/γ)*charge c x := by
    rw [charge,charge,abs_mul,abs_of_pos (mul_pos hr.1 (div_pos (T_pos s ht) hg))]
    ring
  rw [← regular S M hg hr (T_pos s ht) he0 hF hcut,hh,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left ha (mul_nonneg (pdf_nn s ht)
    (mul_pos hr.1 (div_pos (T_pos s ht) hg)).le)).trans_eq ?_
  change _ = r*(∫ h in Icc (-L) L, pdf s t * (T s t/γ)*charge c (f h))
  rw [integral_const_mul]
  ring
end Planar.LB.Patch
