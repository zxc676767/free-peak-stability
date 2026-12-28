import LAChord
import LAKernel

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LA
open Dimension ND BP Ref CX JS JGTV
variable {s u v a b x y t l r c d e : ℝ} {z : Space 2} {f : Space 2 → ℝ}

def gain (s u v : ℝ) (f : Space 2 → ℝ) :=
  slopeF s u v f^2 / ((T s u+offsetF s u v f)*(T s v+offsetF s u v f))

theorem cancellation (hc : 0≤c) (hx : 0<x) (hu : 0<u) (hv : 0<v) :
    (T s x+c)^2*(w s c x-w s c u)*(w s c x-w s c v)=
      (T s x-T s u)*(T s x-T s v)/((T s u+c)*(T s v+c)) := by
  have hp (y) (hy : 0<y) : 0<T s y+c := add_pos_of_pos_of_nonneg (T_pos s hy) hc
  unfold w
  field_simp [(hp x hx).ne',(hp u hu).ne',(hp v hv).ne']
  ring

theorem test_identity (hf : Law s f) (hk : 0<slopeF s u v f) (hc : 0≤offsetF s u v f)
    (h : Roots 2 s u v) (hx : 0<x) (z : Space 2) (e : ℝ) :
    Real.exp (-x)*(secant s u v f x)^2*(test s u v f z e x*q u v x) =
      gain s u v f*e*kernel s u v x -
        diff 2 (profile s f) (secant s u v f) x*q u v x := by
  rw [diff,← H_volume hf (by decide) hk hc z hx]
  have he := cancellation (s:=s) hc hx h.lo (h.lo.trans h.hi)
  rw [test,gain,kernel,secant,model,BP.high]
  linear_combination (Real.exp (-x)*slopeF s u v f^2*e*q u v x) * he

theorem gain_limit (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) :
    Tendsto (gain s u v) (near 2 s) (𝓝 (normC 2 s/(T s u*T s v))) := by
  have hh := offset_limit (by decide) hs h
  have h₁ := hh.const_add (T s u)
  have h₂ := hh.const_add (T s v)
  rw [add_zero] at h₁ h₂
  have h₃ := (slope_limit (by decide) hs h).pow 2
  rw [target,one_div,Real.rpow_inv_natCast_pow (tilted_exact hs).1.le (by decide)] at h₃
  exact h₃.div (h₁.mul h₂) (mul_pos (T_pos s h.lo) (T_pos s (h.lo.trans h.hi))).ne'

end Planar.LA
