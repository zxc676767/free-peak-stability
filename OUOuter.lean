import OPVary
import OPAsymptote
import ORTilt

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OU
open Dimension NI ND NP NJ OQ ON OP OR
variable {m : ℕ} {X Y : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E a b d x : ℝ} {f : Dir (m+2) → ℝ}
  {δ α β : ℕ → ℝ}

/-- The cost of shortening one endpoint is measured by the divided
difference of the homothety factor. This estimate is exact when the
outer section has volume one. -/
theorem outer_comparison (ha : a∈Ioo (0:ℝ) 1) (hb : 0<b)
    (hc : volume.real (ON.segment X (b • Y) a)≤1) (d : ℝ) :
    (lam 1 b a)^(m+2)*ON.excess X Y (2*(d/a)) (OR.tilt 1 b a) ≤
      (a^3/4*divided (m+2) 1 (lam 1 b a))*((1-b)/d^2) := by
  have hp := lam_pos zero_lt_one hb ha
  have hs := tilt_segment X Y zero_lt_one hb ha
  rw [one_smul] at hs
  rw [hs,NI.smul_volume _ hp.le] at hc
  have he := divided_eq (m+2) 1 (lam 1 b a)
  rw [one_pow,show 1-lam 1 b a=a*(1-b) by unfold lam;ring] at he
  have hh : (lam 1 b a)^(m+2) *
      (volume.real (ON.segment X Y (OR.tilt 1 b a))-1) ≤
      a*(1-b)*divided (m+2) 1 (lam 1 b a) := by
    rw [←he,mul_sub,mul_one]
    exact sub_le_sub hc le_rfl
  have hu := mul_le_mul_of_nonneg_right hh
    (show 0≤a^2/4/d^2 by positivity)
  rw [ON.excess]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,←inv_pow] at hu ⊢
  convert hu using 1 <;> ring

/-- Sharp lower bound for the outer radial contraction. The moving
weights need only converge to an interior parameter. -/
theorem outer (h : Aligned X S T H (fun j => δ j/α j) f)
    (hE : Moving X 0 2 f E) (hx : x∈Ioo (0:ℝ) 1)
    (ha : Tendsto α atTop (𝓝 x)) (hb : Tendsto β atTop (𝓝 1))
    (hc : ∀ᶠ j in atTop, volume.real (ON.segment (S j) (β j • T j) (α j))≤1) :
    Lower (fun j => (1-β j)/δ j^2) (2*((m+1:ℕ):ℝ)*(1-x)/x^2*E) := by
  let w := fun j => lam 1 (β j) (α j)
  let τ := fun j => OR.tilt 1 (β j) (α j)
  have hw : Tendsto w atTop (𝓝 1) := by
    simpa only [w,lam,mul_one,sub_add_cancel] using
      ((ha.const_sub 1).mul_const 1).add (ha.mul hb)
  have ht : Tendsto τ atTop (𝓝 x) := by
    simpa only [τ,OR.tilt,w,mul_one,div_one] using (ha.mul hb).div hw one_ne_zero
  have hl : Lower (fun j => ON.excess (S j) (T j) (2*(δ j/α j)) (τ j))
      (factor m x*E) := fun _ he => sharp_moving h hE hx ht he
  have hh := hl.scale (hw.pow (m+2)) (by positivity)
  rw [one_pow,one_mul] at hh
  have hD : Tendsto (fun j => divided (m+2) 1 (w j)) atTop (𝓝 ((m+2:ℕ):ℝ)) := by
    have hp : Tendsto (fun j => ((1:ℝ),w j)) atTop (𝓝 (1,1)) :=
      tendsto_const_nhds.prodMk_nhds hw
    have hd := ((divided_cont (m+2)).tendsto ((1:ℝ),1)).comp hp
    simpa only [Function.comp_apply,divided_diag,one_pow,mul_one] using hd
  have hu := ((ha.pow 3).div_const 4).mul hD
  have hp : 0<x^3/4*((m+2:ℕ):ℝ) := by have := hx.1; positivity
  refine Lower.unscale ?_ hu hp
  rw [show x^3/4*((m+2:ℕ):ℝ)*(2*((m+1:ℕ):ℝ)*(1-x)/x^2*E) = factor m x*E by
    have hx' := hx.1
    unfold factor
    field_simp
    ring]
  refine hh.raise ?_
  filter_upwards [ha.eventually (Ioo_mem_nhds hx.1 hx.2),hb.eventually_const_lt zero_lt_one,hc]
    with j hj hj' hvol
  exact outer_comparison hj hj' hvol (δ j)

/-- Exact slack in the outer comparison. -/
theorem outer_identity (ha : a∈Ioo (0:ℝ) 1) (hb : 0<b)
    (X Y : Set (Space (m+2))) (d : ℝ) :
    (lam 1 b a)^(m+2)*ON.excess X Y (2*(d/a)) (OR.tilt 1 b a) +
      (a^2/4)*((1-volume.real (ON.segment X (b • Y) a))/d^2) =
      (a^3/4*divided (m+2) 1 (lam 1 b a))*((1-b)/d^2) := by
  have hp := lam_pos zero_lt_one hb ha
  have hs := tilt_segment X Y zero_lt_one hb ha
  rw [one_smul] at hs
  have he := divided_eq (m+2) 1 (lam 1 b a)
  rw [one_pow,show 1-lam 1 b a=a*(1-b) by unfold lam;ring] at he
  rw [ON.excess,hs,NI.smul_volume _ hp.le]
  refine Eq.trans (b:=(1-(lam 1 b a)^(m+2))*(a^2/4/d^2)) ?_ ?_
  · simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,←inv_pow]
    ring
  rw [he]
  ring

private theorem cancel_limit {P F : ℕ → ℝ} {p v : ℝ}
    (hp : Tendsto P atTop (𝓝 p)) (hp' : 0<p)
    (h : Tendsto (fun j => P j*F j) atTop (𝓝 (p*v))) :
    Tendsto F atTop (𝓝 v) := by
  have hh := (hp.inv₀ hp'.ne').mul h
  rw [inv_mul_cancel_left₀ hp'.ne'] at hh
  refine hh.congr' ?_
  filter_upwards [hp.eventually_const_lt hp'] with j hj
  exact inv_mul_cancel_left₀ hj.ne' _

private theorem balance {P Q R U V W : ℕ → ℝ} {q r u w : ℝ}
    (hp : Tendsto P atTop (𝓝 1)) (hq : Tendsto Q atTop (𝓝 q))
    (hr : Tendsto R atTop (𝓝 r)) (hq' : 0<q) (hr' : 0<r)
    (hu : Lower U u) (he : r*w=u)
    (hv : ∀ᶠ j in atTop, 0≤V j)
    (h : ∀ᶠ j in atTop, P j*U j + Q j*V j = R j*W j) :
    Tendsto W atTop (𝓝 w) ↔ Tendsto U atTop (𝓝 u) ∧ Tendsto V atTop (𝓝 0) := by
  constructor
  · intro hw
    have hh := hr.mul hw
    rw [he] at hh
    have hb : Tendsto (fun j => P j*U j) atTop (𝓝 u) := by
      have hl := hu.scale hp zero_lt_one
      rw [one_mul] at hl
      refine tendsto_order.mpr ⟨hl,fun c hc => ?_⟩
      filter_upwards [hv,h,hq.eventually_const_lt hq',hh.eventually_lt_const hc]
        with j hj hj' h₁ h₂
      exact (le_add_of_nonneg_right (mul_nonneg h₁.le hj)).trans_lt (hj'.trans_lt h₂)
    refine ⟨cancel_limit hp zero_lt_one (by rw [one_mul];exact hb),cancel_limit hq hq' ?_⟩
    have hg := hh.sub hb
    rw [sub_self] at hg
    rw [mul_zero]
    refine hg.congr' ?_
    filter_upwards [h] with j hj
    exact sub_eq_of_eq_add' hj.symm
  rintro ⟨h₁,h₂⟩
  have hh := (hp.mul h₁).add (hq.mul h₂)
  rw [one_mul,mul_zero,add_zero] at hh
  exact cancel_limit hr hr' (by rw [he]; exact hh.congr' h)

/-- Equality in the outer step holds precisely when the outer cap is
saturated to second order and the inner normalized excess is optimal. -/
theorem outer_iff (h : Aligned X S T H (fun j => δ j/α j) f)
    (hE : Moving X 0 2 f E) (hx : x∈Ioo (0:ℝ) 1)
    (ha : Tendsto α atTop (𝓝 x)) (hb : Tendsto β atTop (𝓝 1))
    (hc : ∀ᶠ j in atTop, volume.real (ON.segment (S j) (β j • T j) (α j))≤1) :
    Tendsto (fun j => (1-β j)/δ j^2) atTop (𝓝 (2*((m+1:ℕ):ℝ)*(1-x)/x^2*E)) ↔
      Tendsto (fun j => ON.excess (S j) (T j) (2*(δ j/α j))
        (OR.tilt 1 (β j) (α j))) atTop (𝓝 (factor m x*E)) ∧
      Tendsto (fun j => (1-volume.real (ON.segment (S j) (β j • T j) (α j)))/δ j^2)
        atTop (𝓝 0) := by
  let w := fun j => lam 1 (β j) (α j)
  let τ := fun j => OR.tilt 1 (β j) (α j)
  have hw : Tendsto w atTop (𝓝 1) := by
    simpa only [w,lam,mul_one,sub_add_cancel] using
      ((ha.const_sub 1).mul_const 1).add (ha.mul hb)
  have ht : Tendsto τ atTop (𝓝 x) := by
    simpa only [τ,OR.tilt,w,mul_one,div_one] using (ha.mul hb).div hw one_ne_zero
  have hl : Lower (fun j => ON.excess (S j) (T j) (2*(δ j/α j)) (τ j))
      (factor m x*E) := fun _ he => sharp_moving h hE hx ht he
  have hp' := hw.pow (m+2)
  rw [one_pow] at hp'
  have hD : Tendsto (fun j => divided (m+2) 1 (w j)) atTop (𝓝 ((m+2:ℕ):ℝ)) := by
    have hp : Tendsto (fun j => ((1:ℝ),w j)) atTop (𝓝 (1,1)) :=
      tendsto_const_nhds.prodMk_nhds hw
    have hd := ((divided_cont (m+2)).tendsto ((1:ℝ),1)).comp hp
    simpa only [Function.comp_apply,divided_diag,one_pow,mul_one] using hd
  have hu := ((ha.pow 3).div_const 4).mul hD
  have hp : 0<x^3/4*((m+2:ℕ):ℝ) := by have := hx.1; positivity
  have hx' := hx.1
  refine balance hp' ((ha.pow 2).div_const 4) hu (by positivity) hp hl ?_ ?_ ?_
  · unfold factor
    field_simp
    ring
  · filter_upwards [hc] with j hj
    exact div_nonneg (sub_nonneg.mpr hj) (sq_nonneg _)
  filter_upwards [ha.eventually (Ioo_mem_nhds hx.1 hx.2),hb.eventually_const_lt zero_lt_one]
    with j hj hj'
  exact outer_identity hj hj' (S j) (T j) (δ j)

end Planar.OU