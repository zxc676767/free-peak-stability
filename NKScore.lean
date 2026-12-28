import NKLaw
import LHScale

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

open JGTV JS KL.Plane
variable {f g : E → ℝ}

structure Observations (s : ℝ) (f g : E → ℝ) : Prop where
  peak : M f = M g
  variance : V.errorV s f = V.errorV s g
  shift : ∀ y>0, ∃ z:E, level g y = LP.move z (level f y)
  slope : ∀ a b, 0<a → a<b → 0<slopeF s a b f

theorem Observations.prof (h : Observations s f g) (hy : 0<y) :
    profile s f y = profile s g y := by
  obtain ⟨z,hz⟩ := h.shift y hy
  simp only [profile,Function.comp_apply,BP.radius,BP.K_T,hz,LP.move_vol,h.peak]

theorem Observations.orig (h : Observations s f g) (hy : 0<y) (P : Set E) :
    mixed (level g y) P = mixed (level f y) P := by
  obtain ⟨z,hz⟩ := h.shift y hy
  rw [hz,LH.symm,LP.move_mixed,LH.symm]

theorem Observations.params (h : Observations s f g) (ha : 0<a) (hb : a<b) :
    JGTV.scale s a b g = JGTV.scale s a b f ∧ offsetF s a b g = offsetF s a b f := by
  simp only [JGTV.scale,h.peak,slopeF,offsetF,JS.offset,JS.slope,h.prof ha,h.prof (ha.trans hb),
    and_self]

theorem Observations.slide (h : Observations s f g) (hf : Law s f)
    (ha : 0<a) (hb : a<b) (hy : 0<y) (z w : E) :
    ∃ q:E, H s a b g z y = LP.move q (H s a b f w y) := by
  obtain ⟨p,hp⟩ := h.shift y hy
  obtain ⟨hk,ho⟩ := h.params ha hb
  have hl := h.slope _ _ ha hb
  have hn : 0≤offsetF s a b f := JS.offset_nn (profile_arc hf (by decide)) ha hb hl
  let d := JGTV.scale s a b f * (T s y+offsetF s a b f)
  let q := d⁻¹ • (z+p-w)
  have hd : 0<d := mul_pos (JGTV.scale_pos hf hl) (add_pos_of_pos_of_nonneg (T_pos s hy) hn)
  have he : d • q = z+p-w := smul_inv_smul₀ hd.ne' _
  refine ⟨q,?_⟩
  simp only [H,HG.body,BP.K_T,hk,ho,hp]
  ext x
  constructor
  · rintro ⟨v,hv,hx⟩
    change v-p=z+d • x at hx
    have hh : w+d • (x+q) = v := by
      rw [smul_add,he]
      calc
        _ = z+d • x+p := by abel
        _ = v := by rw [← hx];abel
    exact ⟨x+q,show w+d • (x+q)∈level f y by rwa [hh],add_sub_cancel_right ..⟩
  rintro ⟨x,hx,rfl⟩
  refine ⟨_,hx,?_⟩
  change w+d • x-p = z+d • (x-q)
  rw [smul_sub,he]
  abel

theorem Observations.mixed_eq (h : Observations s f g) (hf : Law s f)
    (ha : 0<a) (hb : a<b) (hy : 0<y) (z w : E) (P : Set E) :
    mixed (H s a b g z y) P = mixed (H s a b f w y) P := by
  obtain ⟨q,hq⟩ := h.slide hf ha hb hy z w
  rw [hq,LH.symm,LP.move_mixed,LH.symm]

theorem Observations.score_eq (h : Observations s f g) (hf : Law s f)
    (ha : 0<a) (hb : a<b) (z w : E) (P : Set E) :
    LH.score s a b g z P = LH.score s a b f w P := by
  rw [LH.score,LH.score,LH.deviation,LH.deviation,h.variance,LH.span,LH.span,
    (h.params ha hb).2,h.mixed_eq hf ha hb ha z w P,h.mixed_eq hf ha hb (ha.trans hb) z w P]

theorem anchored_slope (hs : 0<1+2*s) (hu : 0<u) (hγ : 0≤γ)
    (ha : 0<a) (hb : a<b) : 0<slopeF s a b (lawFn s u γ) := by
  have hp := T_pos s ha
  have hq := T_pos s (ha.trans hb)
  have ht := T_strict s hb
  obtain ⟨hf,hM,hL⟩ := LB.normalized hs hu hγ
  apply div_pos (sub_pos.mpr ?_) (sub_pos.mpr ht)
  simp only [profile,Function.comp_apply,BP.radius,BP.K_T,hL a ha,hL b (ha.trans hb),
    slice_volume hu hγ hp.le,slice_volume hu hγ hq.le]
  refine Real.rpow_lt_rpow (by have := hf.M_eq.1;have := vol_pos hu;positivity) ?_ (by positivity)
  exact mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ht hp.le (by decide)) (vol_pos hu))
    (mul_le_mul_of_nonneg_left ht.le hγ)) hf.M_eq.1

end Planar.NK
