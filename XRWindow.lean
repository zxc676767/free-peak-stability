import XRMeas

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

structure Valid (A : Set KG.E) (γ η : ℝ) (z : E) (f : ℝ → E) (B d L r : ℝ) : Prop where
  cont : Continuous f
  small : |d| ≤ B
  test : ∀ t>0, B*γ ≤ L*(r*t) → ∀ h∈Icc (-L) L,
    γ • z + (r*t) • f h ∈ model A γ η t ↔ -(γ*d/(r*t)) ≤ h

def sample (A : Set KG.E) (F : Set E) (γ η : ℝ) (z : E) (f : ℝ → E) (r t h : ℝ) :=
  (model A γ η t).indicator (fun _ => (1:ℝ)) (γ • z + t • r • f h) -
    F.indicator (fun _ => (1:ℝ)) (r • f h)

theorem gap (hA : IsCompact A) (hF : IsCompact F) (hg : 0<γ) (hr : 0<r)
    (ht : 0<t) (h : Valid A γ η z f B d L r) (hcut : B*γ ≤ L*(r*t)) :
    IntegrableOn (sample A F γ η z f r t) (Icc (-L) L) ∧
    r*(t/γ)*(∫ y in Icc (-L) L, sample A F γ η z f r t y) = d-t*slope F f L γ r := by
  let C := {y | γ • z + t • r • f y ∈ model A γ η t}
  let Y := {y | r • f y ∈ F}
  have hf := h.cont
  have ha : MeasurableSet C := (model_meas hA γ η).preimage
    (show Measurable (fun y => (t,γ • z + t • r • f y)) by fun_prop)
  have hc : MeasurableSet Y := hF.measurableSet.preimage (by fun_prop)
  have hi : Integrable (fun _ => (1:ℝ)) (volume.restrict (Icc (-L) L)) := integrable_const _
  have he : sample A F γ η z f r t = fun y =>
      C.indicator (fun _ => (1:ℝ)) y - Y.indicator (fun _ => (1:ℝ)) y := rfl
  have hd : |γ*d/(r*t)| ≤ L := by
    rw [abs_div,abs_of_pos (mul_pos hr ht),abs_mul,abs_of_pos hg,div_le_iff₀ (mul_pos hr ht)]
    exact (mul_le_mul_of_nonneg_left h.small hg.le).trans (by rwa [mul_comm γ])
  have hw : Icc (-L) L ∩ C = Icc (-(γ*d/(r*t))) L := by
    ext y
    simp only [C,mem_inter_iff,mem_setOf_eq,smul_smul,mul_comm t r]
    constructor
    · rintro ⟨hy,hc'⟩
      exact ⟨(h.test t ht hcut y hy).mp hc',hy.2⟩
    intro hy
    have hh : y ∈ Icc (-L) L := ⟨(neg_le_neg (abs_le.mp hd).2).trans hy.1,hy.2⟩
    exact ⟨hh,(h.test t ht hcut y hh).mpr hy.1⟩
  rw [he]
  refine ⟨(hi.indicator ha).sub (hi.indicator hc),?_⟩
  rw [integral_sub (hi.indicator ha) (hi.indicator hc),setIntegral_indicator ha,
    setIntegral_indicator hc,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one,hw,Real.volume_real_Icc,max_eq_left
      (sub_nonneg.mpr ((neg_le_abs _).trans hd))]
  change r*(t/γ)*((L- -(γ*d/(r*t)))-area F f L r) = _
  unfold Patch.slope
  field_simp
  ring

theorem step (hA : IsCompact A) (hF : IsCompact F) (hs : 0 < 1+2*s) (hg : 0 < γ)
    (hc : c ∈ Icc (-1:ℝ) 1) (h : Valid A γ η z f B d L r)
    (hL : 0<L) (hB : 0 < B) (hr : r ∈ Ioc (0:ℝ) 1) (ht : 0 < t) :
    pdf s t * charge c (d-T s t*slope F f L γ r) ≤
      r * (∫ y in Icc (-L) L, loss s c A γ η z F t (r • f y)) +
      pen B (scale B L) L γ s r t := by
  have hD : 0 < scale B L := div_pos hB hL
  rcases le_or_gt (B*γ) (L*(r*T s t)) with hcut|hcut
  · obtain ⟨hi,hx⟩ := gap hA hF hg hr.1 (T_pos s ht) h hcut
    let g := sample A F γ η z f r (T s t)
    have ha : charge c (∫ y in Icc (-L) L, g y) ≤ ∫ y in Icc (-L) L, charge c (g y) := by
      unfold charge g
      rw [integral_sub hi.abs (hi.const_mul _),integral_const_mul]
      exact sub_le_sub abs_integral_le_integral_abs le_rfl
    have hh (x : ℝ) : charge c (r*(T s t/γ)*x) = r*(T s t/γ)*charge c x := by
      rw [charge,charge,abs_mul,abs_of_pos (mul_pos hr.1 (div_pos (T_pos s ht) hg))]
      ring
    refine le_trans ?_ (le_add_of_nonneg_right (pen_nn hs hB hD hL.le γ r ht))
    rw [← hx,hh,← mul_assoc]
    refine (mul_le_mul_of_nonneg_left ha (mul_nonneg (pdf_nn s ht)
      (mul_pos hr.1 (div_pos (T_pos s ht) hg)).le)).trans_eq ?_
    change _ = r*(∫ y in Icc (-L) L, pdf s t * (T s t/γ)*charge c (g y))
    rw [integral_const_mul]
    ring
  have hv : r*T s t ≤ scale B L*γ := by
    rw [Patch.scale,div_mul_eq_mul_div,le_div_iff₀ hL,mul_comm _ L]
    exact hcut.le
  exact (small_cut hs hc hB hD hL.le hg ht h.small (Patch.slope_bound F f hL.le hg hr.1.le)
    hv).trans (le_add_of_nonneg_left (mul_nonneg hr.1.le (integral_nonneg
      fun y => (loss_bounds hg hc s η z F A ht (r • f y)).1)))

end Planar.XR
