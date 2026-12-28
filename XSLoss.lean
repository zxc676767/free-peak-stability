import XSArea
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XS
open Dimension ND Ref BP BL PR LB
variable {s u γ m a b d r t y c p D η τ C : ℝ} {f g : E → ℝ} {x z : E}
  {A : Set KG.E} {S : KG.Profile A} {K X : Set E} {U V₁ : ℝ → ℝ}

theorem scaled_iff (A : Set KG.E) (hp : 0<p) (q : E) :
    Patch.splitE (p • q) ∈ (p*t) • A + PX.vertical (p*γ) ↔ Patch.splitE q ∈ t • A + PX.vertical γ := by
  rw [scale_layer hp]
  change p • Patch.splitE q ∈ _ ↔ _
  constructor
  · rintro ⟨a,ha,he⟩
    exact (smul_right_injective _ hp.ne' he) ▸ ha
  exact fun h => ⟨_,h,rfl⟩

theorem input_iff (_hs : 0<1+2*s) (H : Tile s A γ f) (hγ : 0<γ)
    (hτ : τ = shift f g) (hg : Law s g) (hp : p=Real.exp (-s*τ))
    (t : ℝ) (x : E) :
    p • x ∈ XR.model A (p*γ) (T (-s) τ/γ) (T s t) ↔
      M g*Real.exp (-t) ≤ f x := by
  have hf := H.law
  have hp' : 0<p := hp.symm ▸ Real.exp_pos _
  have he : T s t-p*γ*(T (-s) τ/γ)=p*T s (t-τ) := by
    rw [mul_assoc,mul_div_cancel₀ _ hγ.ne',hp,shift_back]
  have hm' := hf.M_eq.1
  have hx : M g*Real.exp (-t)=M f*Real.exp (-(t-τ)) := by
    rw [show -(t-τ)=τ+(-t) by ring,Real.exp_add,← mul_assoc,hτ,shift,Real.exp_sub,
      Real.exp_log hg.M_eq.1,Real.exp_log hm',mul_div_cancel₀ _ hm'.ne']

  rw [XR.model,mem_setOf_eq,he,mul_nonneg_iff_of_pos_left hp',scaled_iff A hp',hx]
  have ht : 0 ≤ T s (t-τ) ↔ 0≤t-τ := by
    simpa only [T_zero] using (T_strict s).le_iff_le (a:=0) (b:=t-τ)
  rw [ht]
  by_cases h : 0≤t-τ
  · change _ ↔ x∈level f (t-τ)
    rw [H.levels _ h,body,mem_setOf_eq,ht]
    rfl
  have hlt := Real.one_lt_exp_iff.mpr (neg_pos.mpr (not_le.mp h))
  have hw := (hf.M_eq.2 x).trans_lt (lt_mul_of_one_lt_right hm' hlt)
  exact iff_of_false (fun h' => h h'.1) (not_le.mpr hw)

theorem loss_pull (hs : 0<1+2*s) (H : Tile s A γ f) (hγ : 0<γ)
    (hτ : τ = shift f g) (hg : Law s g) (hp : p=Real.exp (-s*τ))
    (hK : Solid K) (h₀ : 0∈K) (hG : g=TD.gauge s (M g) K (γ • z)) (ht : 0<t) :
    XR.loss s c A (p*γ) (T (-s) τ/γ) z (shell K 0 p) t = fun x =>
    (T s t/p)^2/(2*γ*weight s p (M g)) *
      charged c (M g) f g (t,γ • z+(T s t/p) • x) := by
  funext x
  let w := M g*Real.exp (-t)
  let y := γ • z+(T s t/p) • x
  have hp' : 0<p := hp.symm ▸ Real.exp_pos _
  have hy : p • y = (p*γ) • z+T s t • x := by
    rw [show y=γ • z+(T s t/p) • x from rfl,smul_add,smul_smul,smul_smul,
      mul_div_cancel₀ _ hp'.ne']
  have ha : layer (M g) f (t,y) =
      w*(XR.model A (p*γ) (T (-s) τ/γ) (T s t)).indicator (fun _ => (1:ℝ)) (p • y) := by
    simp only [layer,indicator,input_iff hs H hγ hτ hg hp,w]
    split <;> simp
  rw [hy] at ha
  have hb : layer (M g) g (t,y) = w*(shell K 0 p).indicator (fun _ => (1:ℝ)) x := by
    simp only [layer,y,indicator,gauge_iff hg hK h₀ hp' hG ht,w]
    split <;> simp
  have hm := hg.M_eq.1
  have hw : 0<w := mul_pos hm (Real.exp_pos _)
  have hh (r : ℝ) : charge c (w*r) = w*charge c r := by
    rw [charge,abs_mul,abs_of_pos hw,charge]
    ring
  change _ = _ * charged _ _ _ _ (t,y)
  rw [charged,ha,hb,← mul_sub,hh,← mul_assoc]
  unfold XR.loss
  congr 1
  have hj := J1pos hs
  unfold pdf weight w
  field_simp
  ring

theorem loss_integral (hs : 0<1+2*s) (H : Tile s A γ f) (hγ : 0<γ)
    (hτ : τ = shift f g) (hg : Law s g) (hp : p=Real.exp (-s*τ))
    (hK : Solid K) (h₀ : 0∈K) (hG : g=TD.gauge s (M g) K (γ • z)) (ht : 0<t) :
    (∫ x, XR.loss s c A (p*γ) (T (-s) τ/γ) z (shell K 0 p) t x) =
      (2*γ*weight s p (M g))⁻¹*(∫ x, charged c (M g) f g (t,x)) := by
  let G := fun x => charged c (M g) f g (t,x)
  have hp' : 0<p := hp.symm ▸ Real.exp_pos _
  have htp := div_pos (T_pos s ht) hp'
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun x => G (γ • z + x)) (T s t/p) (hR:=htp.le)
  rw [integral_add_left_eq_self,smul_eq_mul,show Module.finrank ℝ E=2 by
    simp [E,Space]] at h
  rw [loss_pull hs H hγ hτ hg hp hK h₀ hG ht,integral_const_mul,h]
  change _ * (_ * ∫ x, G x) = _ * ∫ x, G x
  rw [← mul_assoc,div_eq_mul_inv,mul_right_comm ((T s t/p)^2),
    mul_inv_cancel₀ (pow_pos htp 2).ne',one_mul]

theorem loss_height (hA : IsCompact A) (hc : c∈Icc (-1:ℝ) 1) (hs : 0<1+2*s) (H : Tile s A γ f) (hγ : 0<γ)
    (hτ : τ = shift f g) (hg : Law s g) (hp : p=Real.exp (-s*τ))
    (hK : Solid K) (h₀ : 0∈K) (hG : g=TD.gauge s (M g) K (γ • z)) :
    Integrable (Function.uncurry (XR.loss s c A (p*γ) (T (-s) τ/γ) z (shell K 0 p))) (pos.prod volume) ∧
    (∫ t, (∫ x, XR.loss s c A (p*γ) (T (-s) τ/γ) z (shell K 0 p) t x) ∂pos) * (γ*weight s p (M g)) ≤ tv f g := by
  have hf := H.law
  have hp' : 0<p := hp.symm ▸ Real.exp_pos _
  have hm := hg.M_eq.1
  have hw' := weight_pos hs hp' hm
  have hi := (charged_int (c:=c) hm hf hg).1
  obtain ⟨hj,hw⟩ := charged_pos hc hm hf hg
  have hpos : ∀ᵐ t ∂pos, 0<t := ae_restrict_mem measurableSet_Ioi
  have he : (fun t => ∫ x, XR.loss s c A (p*γ) (T (-s) τ/γ) z (shell K 0 p) t x) =ᵐ[pos] fun t =>
        (2*γ*weight s p (M g))⁻¹*(∫ x, charged c (M g) f g (t,x)) :=
    hpos.mono fun _ ht => loss_integral hs H hγ hτ hg hp hK h₀ hG ht
  constructor
  · apply (integrable_prod_iff (XR.loss_meas hA (shell_solid hK hp').compact (measurable_const (a:=c)) s (p*γ) (T (-s) τ/γ) z).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hpos,ae_restrict_of_ae hi.prod_right_ae] with t ht hi'
      change Integrable (XR.loss s c A (p*γ) (T (-s) τ/γ) z (shell K 0 p) t)
      rw [loss_pull hs H hγ hτ hg hp hK h₀ hG ht]
      have hu := ((measurePreserving_add_left volume (γ • z)).integrable_comp hi'.1).mpr hi'
      exact (hu.comp_smul (div_pos (T_pos s ht) hp').ne').const_mul _
    refine (hj.const_mul ((2*γ*weight s p (M g))⁻¹)).congr ?_
    filter_upwards [hpos,he] with t ht he'
    rw [← he']
    simp only [Function.uncurry,Real.norm_of_nonneg (XR.loss_bounds (mul_pos hp' hγ) hc s (T (-s) τ/γ) z (shell K 0 p) A ht _ |>.1)]
  rw [integral_congr_ae he,integral_const_mul,mul_right_comm ((2*γ*weight s p (M g))⁻¹),
    show (2*γ*weight s p (M g))⁻¹*(γ*weight s p (M g))=1/2 by field_simp;ring]
  linarith only [hw]



end Planar.XS
