import LMMeasure
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LM
open Dimension LI
variable {n : ℕ} {r a b x y t : ℝ}

variable {A B : Set (E n)}
theorem mid_back (cb : Convex ℝ B) (hr : 0<r) (hs : r≤1)
    (p : E n) (hp : p∈((1+r)/2)⁻¹ • middle A (r • B))
    (y : E n) (hy : y∈B) :
    ((1+r)/2) • p+((1-r)/2) • y ∈ middle A B := by
  rcases hp with ⟨q,hq,rfl⟩
  rw [smul_inv_smul₀ (by positivity : (1+r)/2 ≠ 0)]
  rcases hq with ⟨_,⟨x,hx,rfl⟩,_,⟨_,⟨b,hb,rfl⟩,rfl⟩,rfl⟩
  have hy' := cb hb hy hr.le (sub_nonneg.mpr hs) (by ring)
  convert mid_mem hx hy' using 1
  module

theorem root_bound (ha : IsCompact A) (ca : Convex ℝ A)
    (hb : IsCompact B) (cb : Convex ℝ B)
    (vb : volume.real B = 1) (hr : 0<r) (hs : r≤1)
    (hp : 0 < volume.real (middle A (r • B))) :
    (volume.real (middle A (r • B)))^(1/((n+1:ℕ):ℝ)) + (1-r)/2 ≤
      (volume.real (middle A B))^(1/((n+1:ℕ):ℝ)) := by
  have hq : 0 < ((1+r)/2)⁻¹ := by positivity
  have hh := bm n ((middle_compact ha (hb.smul r)).smul ((1+r)/2)⁻¹)
    hb (middle_compact ha hb) ((middle_convex ca (cb.smul r)).smul _) cb
    (middle_convex ca cb) (by rw [scaled _ hq]; positivity)
    (by rw [vb];norm_num) (by positivity : 0 ≤ (1+r)/2)
    (by linarith : 0 ≤ (1-r)/2) (by ring) (mid_back cb hr hs)
  rw [root_scaled _ hq,vb,Real.one_rpow,mul_one,← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul] at hh
  exact hh

end Planar.LM
