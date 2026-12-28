import PHDual
import OKJoint

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PH
open Dimension NP NJ LP KL.Plane ND JS
variable {K X₀ P J : Set (Space 2)} {e : KG.E ≃L[ℝ] Space 2}
  {z : Space 2} {s u v p g k c a d : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ} {w : Ω → ℝ}
  {F : ℕ → Space 2 → ℝ} {m : ℕ → LH.Map₂} {o b₀ : ℕ → Space 2}
  {U : Dual 2 → ℝ} {A L : ℝ → ℝ}

attribute [local instance] LB.unit_prob

theorem test (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (ht : OC.Limit s u v F m o b₀ X₀ U) (hz : z ∈ X₀)
    (he : MeasurePreserving e volume volume) (hsurf : M.surface e (center X₀ z))
    (hq : LB.QData s A L) (hmem : c ∈ Ioo (-1:ℝ) 1)
    (hw : Weight μ w (A c+L (-c))) (hb : M.balanced w)
    (hm : (∫ ω, w ω * M.obs (e ⁻¹' center X₀ z) ω ∂μ) = 2*A c)
    (hc : ∀ᵐ ω ∂μ, 0 < M.obs (e ⁻¹' center X₀ z) ω → w ω ≤ A c+A (-c)) :
    ∃ P J, LX.Test X₀ P J A L c ∧ 0 ∈ P ∧ M.test e w P ∧
      LH.Summand X₀ P (A c+L (-c)) ∧ OC.response s u v U P = (∫ ω, OC.act M e w U ω ∂μ) / OC.width s u v ∧
      |(∫ ω, OC.act M e w U ω ∂μ) / OC.width s u v| ≤ LH.length X₀ P ∧
      LH.length X₀ P ≤ FG.objective A L c := by
  letI := LB.ν_prob (s:=s) (by norm_num at hs; exact hs)
  obtain ⟨⟨_,hA⟩,⟨_,hL⟩⟩ := hq
  have hneg : -c ∈ Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hmem.2,by linarith only [hmem.1]⟩
  have hr := add_pos (HP.quantile_pos hA hmem) (HP.quantile_pos hL hneg)
  obtain ⟨P,J,hPJ,h₀,hw',hs',hres,h₁,h₂⟩ := dual hs h ht hz he hsurf hr hw hb hm hc
  refine ⟨P,J,hPJ.test hmem,h₀,hw',hs',hres,h₁,?_⟩
  rwa [FG.objective,mul_comm (A (-c))]

theorem objective (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (ht : OC.Limit s u v F m o b₀ X₀ U) (hz : z ∈ X₀)
    (he : MeasurePreserving e volume volume) (hsurf : M.surface e (center X₀ z))
    (hw : Weight μ w (A c+L (-c))) (hb : M.balanced w)
    (hm : (∫ ω, w ω * M.obs (e ⁻¹' center X₀ z) ω ∂μ) = 2*A c)
    (hc : ∀ᵐ ω ∂μ, 0 < M.obs (e ⁻¹' center X₀ z) ω → w ω ≤ A c+A (-c)) : |(∫ ω, OC.act M e w U ω ∂μ) / OC.width s u v| ≤ FG.objective A L c := by
  rw [FG.objective,mul_comm (A (-c))]
  exact bound_all hs h ht hz he hsurf hw hb hm hc

theorem peak_closed (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (ht : OC.Limit s u v F m o b₀ X₀ U) (hz : z ∈ X₀)
    (he : MeasurePreserving e volume volume) (hsurf : M.surface e (center X₀ z))
    (ha : LX.Peak A L a) (hmem : c ∈ Icc (-1:ℝ) 1)
    (hw : Weight μ w (A c+L (-c))) (hb : M.balanced w)
    (hm : (∫ ω, w ω * M.obs (e ⁻¹' center X₀ z) ω ∂μ) = 2*A c)
    (hc : ∀ᵐ ω ∂μ, 0 < M.obs (e ⁻¹' center X₀ z) ω → w ω ≤ A c+A (-c)) : |(∫ ω, OC.act M e w U ω ∂μ) / OC.width s u v| ≤ FG.objective A L a :=
  (objective hs h ht hz he hsurf hw hb hm hc).trans (ha.2.2 hmem)

theorem peak (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (ht : OC.Limit s u v F m o b₀ X₀ U) (hz : z ∈ X₀)
    (he : MeasurePreserving e volume volume) (hsurf : M.surface e (center X₀ z))
    (hq : LB.QData s A L) (ha : LX.Peak A L a) (hmem : c ∈ Ioo (-1:ℝ) 1)
    (hw : Weight μ w (A c+L (-c))) (hb : M.balanced w)
    (hm : (∫ ω, w ω * M.obs (e ⁻¹' center X₀ z) ω ∂μ) = 2*A c)
    (hc : ∀ᵐ ω ∂μ, 0 < M.obs (e ⁻¹' center X₀ z) ω → w ω ≤ A c+A (-c)) : |(∫ ω, OC.act M e w U ω ∂μ) / OC.width s u v| ≤ FG.objective A L a := by
  obtain ⟨_,_,_,_,_,_,_,h₁,h₂⟩ := test hs h ht hz he hsurf hq hmem hw hb hm hc
  exact (h₁.trans h₂).trans (ha.2.2 (Ioo_subset_Icc_self hmem))

theorem scaled (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (ht : OC.Limit s u v F m o b₀ X₀ U) (hz : z ∈ X₀)
    (he : MeasurePreserving e volume volume) (hsurf : M.surface e (center X₀ z))
    (ha : LX.Peak A L a) (hmem : c ∈ Icc (-1:ℝ) 1)
    (hw : Weight μ w (A c+L (-c))) (hb : M.balanced w)
    (hm : (∫ ω, w ω * M.obs (e ⁻¹' center X₀ z) ω ∂μ) = 2*A c)
    (hc : ∀ᵐ ω ∂μ, 0 < M.obs (e ⁻¹' center X₀ z) ω → w ω ≤ A c+A (-c)) :
    (1+2*s)/2 * |(∫ ω, OC.act M e w U ω ∂μ) / OC.width s u v| ≤ OK.sharp s A L a := by
  have hs' : 0 < 1+2*s := by norm_num at hs; exact hs
  exact mul_le_mul_of_nonneg_left
    (peak_closed hs h ht hz he hsurf ha hmem hw hb hm hc) (by positivity)

end Planar.PH
