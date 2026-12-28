import LJBound
import LJDeviation
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.LJ
open Dimension
variable {n : ℕ} {t : ℝ}
variable {S : Base n} {F G W H D : Space n → ℝ}
open KD (frac ratio_in)
def dev (S : Base n) (H : Space n → ℝ) := ∫ x, |H x - ∫ y, H y ∂μ S| ∂μ S

theorem Control.integrated (h : Control S H D W t)
    (hh : Integrable H (μ S)) (hd : Integrable D (μ S)) (hw : Integrable W (μ S))
    (hn : ∀ x ∈ S.carrier, 0 ≤ W x) (m : ℕ) :
    (1-t)*t*dev S H ≤ 8*2^n/((m:ℝ)+2)*(∫ x, W x ∂μ S) +
      2*2^n*((m:ℝ)+2)*(∫ x, D x ∂μ S) := by
  let B := 2^n*∫ x, D x ∂μ S
  have hs (i : ℕ) (hi : i ≤ m+2) : Bound S (fun z => D (P m i z)) B :=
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
  · filter_upwards [on_pair S] with z hz
    exact h.line m hz
  unfold B
  ring
end Planar.LJ
