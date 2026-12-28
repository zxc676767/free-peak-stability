import MHData
import MHScalar
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane LB
variable {K P J Q D A B : Set (Space 2)}
  {s u v e t R a c M b : ℝ} {U W : ℝ → ℝ}
  {h : Set (Space 2) → ℝ}
attribute [local instance] LB.unit_prob

theorem LocalEstimate.direction (hh : LocalEstimate K h e)
    (hm : 0<M) (he : 0<e) (ht : 0<t) (hp : SmallPart K P)
    (hl : length K P≤M) (hq : SmallPart K Q) :
    |h Q-cross K P Q/M| ≤ 8*e+(M-h P+e*(4+t*4))/t+t*8/M := by
  obtain ⟨D,R,hd,hr,hr',hs⟩ := hq.split
  have hd' : SmallPart K D := ⟨hd,Q,R,hq.body,hr,hr',(add_comm _ _).trans hs⟩
  have hk := body hh.solid
  have hb (B) (hx : SmallPart K B) :
      length K (P+t • B)^2≤M^2+2*t*cross K P B+t^2*4^2 := by
    rw [expand hk hh.unit hp.body hx.body ht.le]
    exact add_le_add (add_le_add (pow_le_pow_left₀ (Real.sqrt_nonneg _) hl _) le_rfl)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (hx.short hh.solid hh.unit) _) (sq_nonneg _))
  have hy := hb D hd'
  rw [opposite hk hh.unit hp.body hq.body hd hr hs,mul_neg,← sub_eq_add_neg] at hy
  have hz := hh.sum Q D hq.body hd
  rw [hs,hh.scale K hk R hr] at hz
  exact scalar_dir hm he.le ht hr hr' hh.zero hz.symm (hh.plus he hp hq ht)
    (hh.plus he hp hd' ht) (hb Q hq) hy

def UniformDirection (K P : ℕ → Set (Space 2))
    (d : ℕ → Set (Space 2) → ℝ) (M : ℝ) :=
  ∀ ε>0, ∀ᶠ i in atTop, ∀ Q, SmallPart (K i) Q →
    |d i Q - cross (K i) (P i) Q/M|<ε

end Planar.LX
