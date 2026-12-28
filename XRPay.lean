import XRWindow
import XRResidual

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

theorem fiber (hA : IsCompact A) (hF : IsCompact F) (hs : 0 < 1+2*s) (hg : 0 < γ)
    (hm : Shadow s c p m) (h : Valid A γ η z f B d L r)
    (hL : 0<L) (hB : 0<B) (hr : r ∈ Ioc (0:ℝ) 1) :
    fee s c d (Patch.slope F f L γ r)-p*d ≤
      r * (∫ y in Icc (-L) L, bill s m A γ η z F (r • f y)) +
      part B (Patch.scale B L) L γ s r := by
  have hi := chart_int hA hF hs hg hm h.cont η z L r
  obtain ⟨hk,hw⟩ := pen_int hs B (Patch.scale B L) L γ r
  obtain ⟨hf,he⟩ := fee_shadow hs hm d (Patch.slope F f L γ r)
  have hj := hi.integral_prod_left.const_mul r
  rw [← he]
  refine (integral_mono_ae hf (hj.add hk) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact step hA hF hs hg (hm.bound t) h hL hB hr ht
  rw [integral_add' hj hk,hw,integral_const_mul,← integral_prod _ hi,integral_prod_symm _ hi]
  rfl

theorem regular (hA : IsCompact A) (hF : IsCompact F) (hs : 0<1+2*s) (hg : 0<γ)
    (hm : Shadow s c p m) (h : Valid A γ η z f B d L 1)
    (hL : 0<L) (hB : 0<B) (hp : Ordinary s c β) :
    (β-p)*d - tax s B L γ ≤ ∫ y in Icc (-L) L, bill s m A γ η z F (f y) := by
  have he := fiber hA hF hs hg hm h hL hB (right_mem_Ioc.mpr zero_lt_one)
  simp only [one_smul,one_mul] at he
  rw [sub_mul]
  exact sub_le_iff_le_add.mpr ((sub_le_sub (hp _ _) le_rfl).trans (he.trans
    (add_le_add le_rfl (part_at_one hB (div_pos hB hL) hL.le _ _))))

theorem wall (hA : IsCompact A) (hF : PR.Solid F) (h₀ : 0∈F)
    (hs : 0<1+2*s) (hg : 0<γ) (h₁ : γ≤1) (hm : Shadow s c p m)
    (h : ∀ r ∈ Ioc (0:ℝ) 1, Valid A γ η z (bottom (1-v)) B d L r)
    (hv : 0<v) (hL : 0<L) (hB : 0<B) (hp : Wall s c β)
    {C : Set E} (hc : MeasurableSet C)
    (hz : ∀ r ∈ Ioc (0:ℝ) 1, ∀ y∈Icc (-L) L, r • bottom (1-v) y ∈ C)
    (hi : Integrable (bill s m A γ η z F)) :
    v*((β-p)*d-tax s B L γ) ≤ ∫ x in C, bill s m A γ η z F x := by
  let l := Patch.slope F (bottom (1-v)) L γ
  have hl : Ray l := slope_ray hF.convex h₀ _ hL.le hg
  have hf := fee_ray_int hs c d hl.integrable
  obtain ⟨hh,he⟩ := part_int hg h₁ B (Patch.scale B L) L s
  let J := fun r => fee s c d (l r)-p*d-part B (Patch.scale B L) L γ s r
  have hj : Integrable J unit := (hf.sub (integrable_const _)).sub hh
  have hm' : (∫ _ : ℝ, p*d ∂unit) = p*d := by
    simp [unit,JW.unit,Real.volume_real_Ioc]
  have hval : (β-p)*d-tax s B L γ ≤ ∫ r, J r ∂unit := by
    unfold J tax
    have hd' : Integrable (fun y => fee s c d (l y)-p*d) unit := hf.sub (integrable_const _)
    rw [integral_sub hd' hh,integral_sub hf (integrable_const _),
      he,hm',sub_mul]
    exact sub_le_sub (sub_le_sub (hp d l hl) le_rfl) le_rfl
  have hu : 0<1-(1-v) := by linarith
  refine (mul_le_mul_of_nonneg_left hval hv.le).trans ?_
  have hfan := fan hi (bill_nn hm hg A η z F) hc hu hz hj
    (fun r hr => sub_le_iff_le_add.mpr (fiber hA hF.compact hs hg hm (h r hr) hL hB hr))
  rwa [sub_sub_cancel] at hfan

end Planar.XR
