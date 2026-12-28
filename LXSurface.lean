import LPSharp
import LXResult
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane
variable {ι : Type*} {L : Filter ι} {K P J Q D A B : Set (Space 2)}
  {s u v p g k R T t a b c d M : ℝ} {F : ι → Space 2 → ℝ}
  {Z : ι → Space 2} {m : ι → Map₂}

open LB LP BP Ref KG
attribute [local instance] LB.unit_prob
variable {U W : ℝ → ℝ}

theorem surface_bound (hs : 0<1+2*s) (h : Roots 2 s u v) (hu : QData s U W)
    (ha : Peak U W a) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ f in near 2 s, ∀ z ∈ BP.K s f (Ref.T s v),
    let K := H s u v f z v
    let B := H s u v f z u
    ∀ (e : KG.E ≃L[ℝ] Space 2), MeasurePreserving e volume volume →
    ∃ M : LP.Data LP.base, M.surface e K ∧
    ∀ c∈Ioo (-1:ℝ) 1, ∀ β, AEStronglyMeasurable (β : LP.Index → ℝ) LP.base →
    (∀ᵐ ω ∂LP.base, β ω ∈ Icc (-W (-c)) (U c)) → M.balanced β →
    (∫ ω, β ω*M.obs (e ⁻¹' K) ω ∂LP.base) = 0 →
    (∀ᵐ ω ∂LP.base, 0 < M.obs (e ⁻¹' K) ω → -U (-c) ≤ β ω) →
    |∫ ω, β ω*M.obs (e ⁻¹' B) ω ∂LP.base| /
      (2*(Real.sqrt (V.errorV s f)*LH.span s u v f)) ≤ FG.objective U W a + ε := by
  letI := ν_prob hs
  obtain ⟨⟨_,hU⟩,⟨_,hW⟩⟩ := hu
  filter_upwards [LP.sharp (by norm_num;exact hs) h (show 0<ε/4 by positivity)] with f hf
  intro z hz K B e hm
  obtain ⟨M,hM,hb⟩ := hf z hz e hm
  refine ⟨M,hM,?_⟩
  intro c hc β hβ hβ' hc' hm' he'
  have hd : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.2,by linarith only [hc.1]⟩
  have h₁ := HP.quantile_pos hU hc
  have h₂ := HP.quantile_pos hW hd
  refine (hb β (U c) (W (-c)) (U (-c)) h₁.le (add_pos h₁ h₂) hβ hβ' hc' hm' he').trans ?_
  have h₃ := (hU.bounds c (Ioo_subset_Icc_self hc)).2
  have h₄ := (hW.bounds (-c) (Ioo_subset_Icc_self hd)).2
  have h₅ : FG.objective U W c ≤ FG.objective U W a := ha.2.2 (Ioo_subset_Icc_self hc)
  rw [mul_comm (W (-c)) (U (-c))]
  change FG.objective U W c + _ + _ ≤ _
  linarith only [h₅,mul_le_mul_of_nonneg_left h₃ he.le,mul_le_mul_of_nonneg_left h₄ he.le,
    mul_lt_mul_of_pos_left hc.1 he]

end Planar.LX
