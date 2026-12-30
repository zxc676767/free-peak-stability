import Z9Trend
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology Classical
namespace Planar.Z9
open Z9S Z8L ND Dimension
set_option maxHeartbeats 1400000
variable {D P Q : Measure ℝ} {p q h k X : ℝ → ℝ} {a b m w t x y : ℝ}

def zed (p q : ℝ → ℝ) (w x : ℝ) := (q x-p x)/w
def ell (X p q : ℝ → ℝ) (w x : ℝ) := zed p q w x - X x*p x

structure Frame (D : Measure ℝ) (X p q : ℝ → ℝ) (w b : ℝ) : Prop where
  hw : 0 < w
  mono : Monotone X
  pm : Measurable p
  qm : Measurable q
  pn : ∀ x, 0 ≤ p x
  qn : ∀ x, 0 ≤ q x
  ip : Integrable p D
  iq : Integrable q D
  xp : Integrable (fun x => X x*p x) D
  xq : Integrable (fun x => X x*q x) D
  x2 : Integrable (fun x => X x^2*p x) D
  hp : ∫ x, p x ∂D = 1
  hq : ∫ x, q x ∂D = 1
  zp : ∫ x, X x*p x ∂D = 0
  eq : ∫ x, X x*q x ∂D = w
  var : ∫ x, X x^2*p x ∂D = b
  det : OrderedRatio p (ell X p q w)

namespace Frame
variable (H : Frame D X p q w b)
include H
theorem zord : OrderedRatio p (zed p q w) := by
  intro x y h
  have he := H.det x y h
  unfold ell at he
  linarith only [he,mul_nonneg (sub_nonneg.mpr (H.mono h)) (mul_nonneg (H.pn x) (H.pn y))]

theorem zi : Integrable (zed p q w) D := (H.iq.sub H.ip).div_const w

theorem zm : Measurable (zed p q w) := (H.qm.sub H.pm).div_const _

theorem z0 : (∫ x, zed p q w x ∂D) = 0 := by
  simp only [zed,integral_div,integral_sub H.iq H.ip,H.hq,H.hp,sub_self,zero_div]

theorem zxi : Integrable (fun x => X x * zed p q w x) D := by
  simpa only [zed,← mul_div_assoc,mul_sub,Pi.sub_apply] using
    (H.xq.sub H.xp).div_const w

theorem zx : (∫ x, X x * zed p q w x ∂D) = 1 := by
  simp only [zed,← mul_div_assoc,mul_sub,integral_div,integral_sub H.xq H.xp,H.eq,H.zp,
    sub_zero,div_self H.hw.ne']

theorem ztrend : Trend D X p (zed p q w) := by
  refine ⟨H.mono,H.pn,?_,H.zord,H.zm,H.zi,H.z0,H.zxi⟩
  intro x hx
  by_contra! h
  exact not_lt_of_ge (div_nonneg (sub_nonneg.mpr (h.trans (H.qn x))) H.hw.le) hx

theorem ltrend : Trend D X p (ell X p q w) := by
  refine ⟨H.mono,H.pn,?_,H.det,H.zm.sub (H.mono.measurable.mul H.pm),H.zi.sub H.xp,?_,?_⟩
  · intro x hx
    by_contra! h
    rw [ell,zed,h.antisymm (H.pn _),mul_zero,sub_zero,sub_zero] at hx
    exact not_lt_of_ge (div_nonneg (H.qn _) H.hw.le) hx
  · rw [show ell X p q w = fun x => zed p q w x-X x*p x from rfl,
        integral_sub H.zi H.xp,H.z0,H.zp,sub_self]
  simpa only [ell,mul_sub,← mul_assoc,sq,Pi.sub_apply] using H.zxi.sub H.x2

theorem lx : (∫ x, X x*ell X p q w x ∂D) = 1-b := by
  simp only [ell,mul_sub,← mul_assoc,← sq]
  rw [integral_sub H.zxi H.x2,H.zx,H.var]

end Frame
end Planar.Z9
