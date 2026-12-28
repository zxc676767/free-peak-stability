import OAResult
import LPExists
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OC
open Dimension NP KG KL.Plane OA
variable {A B C P K : Set (Space 2)} {e : E ≃L[ℝ] Space 2}
  {δ R : ℝ} {w : Space 2} {p : Dual 2}

def form (e : E ≃L[ℝ] Space 2) (x : E) : Dual 2 :=
  let b := (x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)+(x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  b.comp e.symm.toContinuousLinearMap

@[simp] theorem point_form (e : E ≃L[ℝ] Space 2) (x : E) :
    point e (form e x)=x := by
  simp [form,point]

theorem form_value (A : Set (Space 2)) (e : E ≃L[ℝ] Space 2) (x : E) :
    supVal A (form e x) = topVal (e ⁻¹' A) x := by
  have h := support e (form e x) A
  rw [readout,point_eq,point_form] at h
  exact (sub_left_inj.mp h).symm

theorem neg_left {U : Set E} (h : KL.Body U) : -LP.left U=topVal U (-1,0) := by
  simpa using horiz h (-1)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def angular (M : LP.Data μ) (e : E ≃L[ℝ] Space 2) (u : Dual 2 → ℝ) (ω : Ω) :=
  M.r ω*u (form e (1,0))+M.l ω*u (form e (-1,0))+
  u (form e (-M.U.τ ω,1))*M.U.m ω + u (form e (-M.D.τ ω,-1))*M.D.m ω

theorem angular_support (M : LP.Data μ) (e : E ≃L[ℝ] Space 2)
    (hA : LH.Body A) : angular M e (supVal A)=M.obs (e ⁻¹' A) := by
  funext ω
  have h := hA.pre e
  have hr : LP.right (e ⁻¹' A)=topVal (e ⁻¹' A) (1,0) := by simpa using horiz h 1
  simp only [angular,form_value,← hr,← neg_left h,LP.Data.obs,LP.Chain.density]
  have h₁ (t : ℝ) : topVal (e ⁻¹' A) (-t,1)=LP.roof (e ⁻¹' A) KL.up t := by
    simp [topVal,LP.roof,KL.up,sub_eq_neg_add]
  have h₂ (t : ℝ) : topVal (e ⁻¹' A) (-t,-1)=LP.roof (e ⁻¹' A) KL.down t := by
    simp [topVal,LP.roof,KL.down,KL.up,sub_eq_neg_add]
  rw [h₁,h₂,mul_neg,← sub_eq_add_neg]

end Planar.OC
