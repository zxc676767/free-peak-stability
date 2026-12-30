import Z8CCross
import Z8CCap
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

theorem ordered.gap (h : ordered X (cap a)) (ha : 0 < a)
    (ix : Integrable X unitM) (ix₂ : Integrable (fun u => X u^2) unitM)
    (hx : ∫ u, X u ∂unitM = m) (hs : ∫ u,X u^2 ∂unitM = 1+m^2)
    (hm : 0 ≤ m) :
    (∫ u,(M a * X u - m * cap a u)^2 ∂unitM) ≤ (M a)^2 - m^2*V a := by
  obtain ⟨ib,ib₂,hb,hb₂⟩ := cap_moments ha
  have ixb : Integrable (fun u => X u * cap a u) unitM := by
    apply ix.norm.mono' (ix.aestronglyMeasurable.mul ib.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    obtain ⟨h₁,h₂⟩ := cap_mem ha hu
    rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg h₁]
    exact mul_le_of_le_one_right (norm_nonneg _) h₂
  have H := h.compare ix ib ib₂ ixb
  rw [hx,hb,hb₂] at H
  have ie : Integrable (fun u => M a^2 * X u^2 + m^2 * cap a u^2) unitM :=
    (ix₂.const_mul _).add (ib₂.const_mul _)
  have e (u : ℝ) : (M a * X u - m * cap a u)^2 =
      M a^2*X u^2 + m^2*cap a u^2 - (2*m*M a)*(X u*cap a u) := by ring
  simp_rw [e]
  rw [integral_sub ie (ixb.const_mul _),integral_add (ix₂.const_mul _) (ib₂.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,hb₂,hs]
  linarith only [mul_le_mul_of_nonneg_left H hm]

theorem ordered.bound (h : ordered X (cap a)) (ha : 0 < a)
    (ix : Integrable X unitM) (ix₂ : Integrable (fun u => X u^2) unitM)
    (hx : ∫ u, X u ∂unitM = m) (hs : ∫ u,X u^2 ∂unitM = 1+m^2)
    (hm : 0 ≤ m) :
    m ≤ M a/Real.sqrt (V a) := by
  have hg := (integral_nonneg (μ:=unitM)
    (fun u => sq_nonneg (M a * X u - m * cap a u))).trans (h.gap ha ix ix₂ hx hs hm)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (Vpos ha))]
  apply le_of_sq_le_sq _ (Mpos ha).le
  rw [mul_pow,Real.sq_sqrt (Vpos ha).le]
  exact sub_nonneg.mp hg

end Planar.Z8C