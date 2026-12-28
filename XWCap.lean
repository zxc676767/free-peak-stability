import XYBase
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XW
open Ref BP LB XY
variable {s y t c x b a u v k g p : ℝ} {U V : ℝ → ℝ}
attribute [local instance] LB.unit_prob


theorem cap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Ω → ℝ} {A : ℝ → Set Ω}
    (h : FG.QuantileData μ H A U) (hc : c∈Icc (-1:ℝ) 1)
    (ha : ∀ᵐ ω ∂μ, a*H ω ≤ b) : b*U c ≤ (b-a)*(1-c) := by
  have hm := h.meas c hc
  have h₁ := h.bias 1 (show (1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  rw [h.upper,setIntegral_univ] at h₁
  have he := integral_add_compl hm h.int
  rw [h.bias _ hc,h₁] at he
  have hj := integral_mono_ae (h.int.integrableOn.const_mul a)
    (integrable_const (μ:=μ.restrict (A c)ᶜ) b) (ae_restrict_of_ae ha)
  rw [integral_const_mul,setIntegral_const,smul_eq_mul,measureReal_compl hm,
    show μ.real univ=1 by simp [Measure.real]] at hj
  rw [h.formula _ hc]
  linarith only [hj,congrArg (fun r => a*r) he]

theorem upper (hs : 0<1+2*s) (hq : QData s U V) (hc : c∈Ioo (-1:ℝ) 1) :
    0<U (-c) ∧ 0<V (-c) ∧ U (-c) ≤ 1+c ∧ V (-c) ≤ 1+c ∧
    (1+2*s)*U (-c) ≤ 1+c ∧ (2*(1+2*s))*V (-c) ≤ (1+2*s+1)*(1+c) := by
  letI := ν_prob hs
  obtain ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩ := hq
  have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.2,by linarith only [hc.1]⟩
  have ht := Ioo_subset_Icc_self hc'
  have hz (y : ℝ) : (2*s)*Z s y ≤ 1+2*s := by
    have h := (decay s y).symm ▸ Real.exp_pos (-s*y)
    unfold Z
    linarith only [mul_pos hs h]
  have hw : ∀ᵐ z ∂unit.prod (ν s), 2*s*W s z ≤ 2*(1+2*s) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae unit_ae] with z hr
    unfold W
    have hb := mul_le_mul_of_nonneg_left (hz z.2) (show 0≤2*z.1 by linarith only [hr.1])
    linarith only [hb,mul_le_mul_of_nonneg_right hr.2 hs.le]
  refine ⟨HP.quantile_pos h₁ hc',HP.quantile_pos h₂ hc',?_,?_,?_,?_⟩
  · simpa using cap h₁ ht (a:=0) (b:=1) (Eventually.of_forall fun _ => by simp)
  · simpa using cap h₂ ht (a:=0) (b:=1) (Eventually.of_forall fun _ => by simp)
  · linarith only [cap h₁ ht (Eventually.of_forall hz)]
  · linarith only [cap h₂ ht hw]

end Planar.XW
