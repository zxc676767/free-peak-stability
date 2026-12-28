import KDBound
import KDCovers

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KD


variable {x y z a b t u v r p q : ℝ} {W F G H D : ℝ → ℝ}
open KA

def dev (H : ℝ → ℝ) := ∫ x, |H x - ∫ y, H y ∂μ| ∂μ

theorem Control.integrated (h : Control H D W t)
    (hh : Integrable H μ) (hd : Integrable D μ) (hw : Integrable W μ)
    (hn : ∀ x ∈ I, 0 ≤ W x) (m : ℕ) :
    (1-t)*t*dev H ≤ 8/((m:ℝ)+2)*(∫ x, W x ∂μ) +
      4*((m:ℝ)+2)*(∫ x, D x ∂μ) := by
  let B := 2*∫ x, D x ∂μ
  have hs (i : ℕ) (hi : i ≤ m+2) : Bound (fun z => D (P m i z)) B :=
    ⟨avg_P hd hi,avg_le_two hd h.defect (ratio_in hi)⟩
  have hsum := Bound.sum (m:=m)
    (f:=fun i z => D (P m (i+1) z)+D (P m (i+2) z))
    (fun i hi => (hs (i+1) (by omega)).add (hs (i+2) (by omega)))
  have hbound := (((step_bound hw hn m).add (hs 1 (by omega))).add
    (hs 0 (by omega))).add hsum
  apply (mul_le_mul_of_nonneg_left (dev_le_pair hh)
    (mul_nonneg (sub_nonneg.mpr h.weight.2) h.weight.1)).trans
  rw [← integral_const_mul]
  refine le_trans (integral_mono_ae ((pair_integrable hh).const_mul _) hbound.1 ?_)
    (hbound.2.trans_eq ?_)
  · filter_upwards [pair_unit] with z hz
    exact h.line m hz
  unfold B
  ring
end Planar.KD
