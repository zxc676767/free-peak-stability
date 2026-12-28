import NDBound
import NDJensen
import NDSlices

/-! Strict superlevel sets are preserved under the weighted sums
of sections, by the lower-dimensional induction hypothesis. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND

open Dimension
variable {n : ℕ} {A B C : Set (Split n)} {x y u v t a b : ℝ}

theorem root_lt (hn : 0 < n) (ht : 0 < t) (hu : 0 < u) (hx : 0 ≤ x) :
    t < x/u^n ↔ t^(1/(n:ℝ))*u < x^(1/(n:ℝ)) := by
  rw [lt_div_iff₀ (pow_pos hu n),one_div,← pow_lt_pow_iff_left₀
    (mul_nonneg (Real.rpow_nonneg ht.le _) hu.le) (Real.rpow_nonneg hx _) hn.ne',
    mul_pow,Real.rpow_inv_natCast_pow ht.le hn.ne',Real.rpow_inv_natCast_pow hx hn.ne']

theorem mix_super (hn : 0 < n) (ih : Bound n (Space n))
    (ha : IsCompact A) (hb : IsCompact B) (hc : IsCompact C)
    (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C)
    (ea : 0 ≤ a) (eb : 0 ≤ b) (e : a+b=1)
    (hm : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C)
    (hu : 0 < u) (hv : 0 < v) (ht : 0 < t)
    (hx : x ∈ super A (u^n) t) (hy : y ∈ super B (v^n) t) :
    a*x+b*y ∈ super C ((a*u+b*v)^n) t := by
  have hx₀ : 0 < height A x :=
    (mul_pos ht (pow_pos hu n)).trans ((lt_div_iff₀ (pow_pos hu n)).mp hx)
  have hy₀ : 0 < height B y :=
    (mul_pos ht (pow_pos hv n)).trans ((lt_div_iff₀ (pow_pos hv n)).mp hy)
  have hx' := (root_lt hn ht hu hx₀.le).mp hx
  have hy' := (root_lt hn ht hv hy₀.le).mp hy
  have h : a * (height A x)^(1/(n:ℝ)) + b * (height B y)^(1/(n:ℝ)) ≤
      (height C (a*x+b*y))^(1/(n:ℝ)) :=
    ih (slice_compact ha x) (slice_compact hb y) (slice_compact hc (a*x+b*y))
      (slice_convex va x) (slice_convex vb y) (slice_convex vc _) hx₀ hy₀ ea eb e
      (fun z hz w hw => hm (x,z) hz (y,w) hw)
  apply (root_lt hn ht (weight_pos hu hv ea eb e)
    (show 0 ≤ height C (a*x+b*y) from measureReal_nonneg)).mpr
  apply lt_of_lt_of_le _ h
  have hp := weight_pos (sub_pos.mpr hx') (sub_pos.mpr hy') ea eb e
  linarith only [hp]

theorem super_convex (hn : 0 < n) (ih : Bound n (Space n))
    (hc : IsCompact C) (vc : Convex ℝ C) (hu : 0 < u) (ht : 0 < t) :
    Convex ℝ (super C (u^n) t) := by
  intro x hx y hy a b ha hb e
  have h := mix_super hn ih hc hc hc vc vc vc ha hb e
    (fun _ h₁ _ h₂ => vc h₁ h₂ ha hb e) hu hu ht hx hy
  rw [← add_mul,e,one_mul] at h
  exact h

end Planar.ND