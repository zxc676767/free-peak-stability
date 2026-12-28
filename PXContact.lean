import PXParallel

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ}
  {w : Ω → ℝ} {U V K : Set (Space 2)} {C : Set KG.E} {ω : Ω}
  {x : Space 2} {z : KG.E} {k : ℝ}

theorem obs_difference (hA : KL.Body A) (hD : KL.Body D) (hC : KL.Body C)
    (h : A ⊆ D) (h' : D ⊆ A+C) (hg : M.goods ω) :
    M.obs D ω-M.obs A ω ∈ Icc 0 (M.obs C ω) := by
  constructor
  · apply sub_nonneg.mpr
    obtain ⟨u,hu,v,hv,a,ha,b,hb,he⟩ := M.att hA ω
    rw [← he]
    exact M.bound hD hg (h hu) (h hv) (h ha) (h hb)
  obtain ⟨u,hu,v,hv,a,ha,b,hb,he⟩ := M.att hD ω
  obtain ⟨u₁,h₁,u₂,h₂,rfl⟩ := h' hu
  obtain ⟨v₁,h₃,v₂,h₄,rfl⟩ := h' hv
  obtain ⟨a₁,h₅,a₂,h₆,rfl⟩ := h' ha
  obtain ⟨b₁,h₇,b₂,h₈,rfl⟩ := h' hb
  rw [sub_le_iff_le_add',← he]
  refine le_trans ?_ (add_le_add (M.bound hA hg h₁ h₃ h₅ h₇) (M.bound hC hg h₂ h₄ h₆ h₈))
  exact le_of_eq (by simp only [Data.lin,map_add,Prod.fst_add];ring)

/-- The ordinary price controls support increments even if the old body
is large, provided the increment is bounded by the centered support. -/
theorem contact_difference (hK : LH.Body K) (hs : M.surface e K)
    (hw : Weight μ w R) (hp : M.test e w P)
    (hc : ∀ᵐ ω ∂μ, 0<M.obs (e ⁻¹' K) ω → w ω ≤ k)
    (hU : LH.Body U) (hV : LH.Body V) (h : U ⊆ V) (h' : V ⊆ U+K) :
    2*mixed V P-2*mixed U P ≤ k*(2*mixed V K-2*mixed U K) := by
  have hd : e ⁻¹' V ⊆ (e ⁻¹' U)+(e ⁻¹' K) := by
    rw [← pre_add]
    exact preimage_mono h'
  have hi := M.int (hU.pre e)
  have hj := M.int (hV.pre e)
  rw [hp _ hV,hp _ hU,hs.2 _ hV,hs.2 _ hU,← integral_sub (hw.int hj) (hw.int hi),
    ← integral_sub hj hi,← integral_const_mul]
  apply integral_mono_ae ((hw.int hj).sub (hw.int hi)) ((hj.sub hi).const_mul _)
  filter_upwards [M.ae_goods,hc] with ω hg hh
  have hb := obs_difference (hU.pre e) (hV.pre e) (hK.pre e) (preimage_mono h) hd hg
  simp only [Pi.sub_apply,← mul_sub]
  rcases hb.1.eq_or_lt with he|he
  · rw [← he,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (hh (he.trans_le hb.2)) hb.1

end Planar.PX
