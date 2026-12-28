import KMHeight

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

variable {η ρ α δ : ℝ} {z : E} {i j : Face}
local instance : IsFiniteMeasure unit := by unfold unit; infer_instance
local instance : SFinite pos := by unfold pos; infer_instance

def gapAt (F : Set E) (γ η : ℝ) (z : E) (p : ℝ → E) (r t h : ℝ) :=
  (model γ η t).indicator (fun _ => (1:ℝ)) (γ • z + t • r • p h) -
    F.indicator (fun _ => (1:ℝ)) (r • p h)

theorem gap_eq (hF : IsCompact F) (hg : 0 < γ) (hp : Continuous p)
    (η : ℝ) (z : E) (L r t : ℝ) :
    IntegrableOn (gapAt F γ η z p r t) (Icc (-L) L) ∧
    (∫ h in Icc (-L) L, gapAt F γ η z p r t h) = diff F γ η z p L (r,t) := by
  let A := {h | γ • z + t • r • p h ∈ model γ η t}
  let C := {h | r • p h ∈ F}
  have ha : MeasurableSet A := (model_meas hg η).preimage
    (show Measurable (fun h => (t,γ • z + t • r • p h)) by fun_prop)
  have hc : MeasurableSet C := hF.measurableSet.preimage (by fun_prop)
  have hi : Integrable (fun _ => (1:ℝ)) (volume.restrict (Icc (-L) L)) := integrable_const _
  have he : gapAt F γ η z p r t = fun h =>
      A.indicator (fun _ => (1:ℝ)) h - C.indicator (fun _ => (1:ℝ)) h := rfl
  rw [he]
  refine ⟨(hi.indicator ha).sub (hi.indicator hc),?_⟩
  rw [integral_sub (hi.indicator ha) (hi.indicator hc),setIntegral_indicator ha,
    setIntegral_indicator hc,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one]
  simp only [A,C,smul_smul,mul_comm t r,diff,input,window,area]

theorem gap_bound (hF : IsCompact F) (hg : 0 < γ) (hp : Continuous p)
    (η : ℝ) (z : E) (L : ℝ) (r : ℝ) (ht : 0 < t) :
    feeUp (fun t => diff F γ η z p L (r,t)) γ t ≤
      ∫ h in Icc (-L) L, loss γ η z F t (r • p h) := by
  let f := gapAt F γ η z p r t
  obtain ⟨hi,he⟩ := gap_eq hF hg hp η z L r t
  have ha : charge (∫ h in Icc (-L) L, f h) ≤ ∫ h in Icc (-L) L, charge (f h) := by
    unfold charge f
    rw [integral_sub hi.abs (hi.const_mul _),integral_const_mul]
    exact sub_le_sub abs_integral_le_integral_abs le_rfl
  have hh (x : ℝ) : charge (t/γ*x) = t/γ*charge x := by
    rw [charge,charge,abs_mul,abs_of_pos (div_pos ht hg)]
    ring
  dsimp only [feeUp]
  rw [hh,← he,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left ha (mul_nonneg (pdf_nn 2 ht.le)
    (div_nonneg ht.le hg.le))).trans_eq (integral_const_mul _ (fun h => charge (f h))).symm
end Planar.JW.Patch
