import Z8CResult
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8C
open ND Dimension
set_option maxHeartbeats 1200000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : Ω → ℝ} {n : ℕ} {f : Space n → ℝ} {a t C : ℝ}

local notation "J" => Ioc (0:ℝ) 1
open JA
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1
variable {X B : ℝ → ℝ} {u v p m b : ℝ}

def ordered (X B : ℝ → ℝ) := ∀ u ∈ I, ∀ v ∈ I, u ≤ v →
  B u ≤ B v ∧ X u * B v ≤ X v * B u

theorem ordered.compare (h : ordered X B)
    (ix : Integrable X unitM) (ib : Integrable B unitM)
    (ib₂ : Integrable (fun u => B u ^ 2) unitM)
    (ixb : Integrable (fun u => X u * B u) unitM) :
    (∫ u, X u ∂unitM)*(∫ u,B u^2 ∂unitM) ≤
      (∫ u,B u ∂unitM)*(∫ u,X u*B u ∂unitM) := by
  have p (u : ℝ) (hu : u ∈ I) (v : ℝ) (hv : v ∈ I) (huv : u ≤ v) :
      X u * B v^2 + B u^2*X v ≤ (X u * B u)*B v + B u*(X v*B v) := by
    obtain ⟨h₁,h₂⟩ := h u hu v hv huv
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  let x := ∫ u, X u ∂unitM
  let b := ∫ u, B u ∂unitM
  let c := ∫ u, B u^2 ∂unitM
  let d := ∫ u, X u*B u ∂unitM
  have e : ∀ᵐ u ∂unitM, X u*c + B u^2*x ≤ (X u*B u)*b + B u*d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have H := integral_mono_ae
      ((ib₂.const_mul (X u)).add (ix.const_mul (B u^2)))
      ((ib.const_mul (X u*B u)).add (ixb.const_mul (B u))) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        rcases le_total u v with h|h
        · exact p u hu v hv h
        simp only [Pi.add_apply]
        linarith only [p v hv u hu h])
    simp only [Pi.add_apply, integral_add (ib₂.const_mul _) (ix.const_mul _),
      integral_add (ib.const_mul _) (ixb.const_mul _),integral_const_mul] at H
    exact H
  have he := integral_mono_ae ((ix.mul_const c).add (ib₂.mul_const x))
    ((ixb.mul_const b).add (ib.mul_const d)) e
  simp only [Pi.add_apply,integral_add (ix.mul_const _) (ib₂.mul_const _),
      integral_add (ixb.mul_const _) (ib.mul_const _),integral_mul_const] at he
  change x*c+c*x ≤ d*b+b*d at he
  change x*c ≤ b*d
  linarith

end Planar.Z8C