import FGReference

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZT
open Ref

variable {n : ℕ} {A P : ℝ} {U V M d l : ℕ → ℝ}

/-- The tail error has an extra power of the small geometrical parameter,
    and the signed volume term vanishes on the normalized scale. -/
theorem normalized (C : ℝ) (hl : ∀ j, 0<l j) (hd : ∀ j, 0<d j)
    (hlittle : Tendsto (fun j => l j^n/d j) atTop (𝓝 0))
    (hp : Tendsto M atTop (𝓝 (1/P)))
    (hu : Tendsto (fun j => U j/(l j*d j)) atTop (𝓝 A))
    (hv : Tendsto (fun j => V j/(l j*d j)) atTop (𝓝 0)) :
    Tendsto (fun j => (M j*(U j+|V j|+2*C*l j^(n+1))/2)/(l j*d j))
      atTop (𝓝 (A/(2*P))) := by
  have h := (hp.mul ((hu.add hv.abs).add (hlittle.const_mul (2*C)))).div_const 2
  rw [abs_zero,mul_zero,add_zero,add_zero,show (1/P)*A/2=A/(2*P) by ring] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  have h₁ := hl j
  have h₂ := hd j
  dsimp only
  rw [abs_div,abs_of_pos (mul_pos h₁ h₂),pow_succ]
  field_simp
  ring

end Planar.ZT
