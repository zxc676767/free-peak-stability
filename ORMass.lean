import ORTilt
import ORUnit
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON
variable {k : ℕ} {ξ : Space (m+2)}

theorem chord_cancel (ha : PR.Solid A) (hb : PR.Solid B) (ht : t∈Ioo (0:ℝ) 1) :
    lam (multiplier A) (multiplier B) t *
      chord (size A B) 0 1 (tilt (multiplier A) (multiplier B) t)=1 := by
  let a := multiplier A
  let b := multiplier B
  have hl : 0<lam a b t := lam_pos (multi_pos ha) (multi_pos hb) ht
  have h₁ : lam a b t*(tilt a b t)=t*b := mul_div_cancel₀ _ hl.ne'
  have h₂ : lam a b t*(1-tilt a b t)=(1-t)*a := by
    rw [mul_sub,mul_one,h₁,lam,add_sub_cancel_right]
  change lam a b t * chord (size A B) 0 1 (tilt a b t)=1
  rw [chord_end ha hb,mul_add,←mul_assoc,←mul_assoc,h₂,h₁,mul_assoc,mul_assoc]
  rw [show a*volRadius A=1 from inv_mul_cancel₀ (vol_pos ha).ne',
    show b*volRadius B=1 from inv_mul_cancel₀ (vol_pos hb).ne',mul_one,mul_one,sub_add_cancel]

theorem size_unit (hx : PR.Solid X) (hy : PR.Solid Y) (ht : t∈Ioo (0:ℝ) 1) :
    size (unitBody X) (unitBody Y) t =
      lam (multiplier X) (multiplier Y) t *
      size X Y (tilt (multiplier X) (multiplier Y) t) := by
  change volRadius (ON.segment (multiplier X • X) (multiplier Y • Y) t)=_
  rw [tilt_segment X Y (multi_pos hx) (multi_pos hy) ht,
    vol_scale _ (lam_pos (multi_pos hx) (multi_pos hy) ht)]
  rfl

theorem unit_gap (hx : PR.Solid X) (hy : PR.Solid Y) (ht : t∈Ioo (0:ℝ) 1) (d : ℝ) :
    ((m+2:ℕ):ℝ)*(size (unitBody X) (unitBody Y) t-1)/d^2 =
      lam (multiplier X) (multiplier Y) t *
      gap X Y d (tilt (multiplier X) (multiplier Y) t) := by
  rw [size_unit hx hy ht,gap]
  have hh := chord_cancel hx hy ht
  rw [←mul_div_assoc, mul_left_comm, mul_sub (lam _ _ _), hh]

theorem excess_factor (X Y : Set (Space (m+2))) (d t : ℝ) :
    ON.excess X Y d t =
      ((∑ i ∈ Finset.range (m+2), size X Y t^i) / ((m+2:ℕ):ℝ)) *
      (((m+2:ℕ):ℝ)*(size X Y t-1)/d^2) := by
  rw [ON.excess,←show size X Y t^(m+2)=volume.real (ON.segment X Y t) from
    CX.rroot measureReal_nonneg (by omega),←geom_sum_mul,←mul_div_assoc,←mul_assoc]
  rw [div_mul_cancel₀ _ (show ((m+2:ℕ):ℝ)≠0 by positivity)]

end Planar.OR
