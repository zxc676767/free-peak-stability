import HBBase
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HB
open Dimension ND BP BL Ref
variable {n m : ℕ} {s a b c u v t y p : ℝ} {x : Space (m+1)}

def rect (l r : Fin n → ℝ) : Set (Space n) := {x | ∀ i, x i ∈ Icc (l i) (r i)}

theorem rect_eq (l r : Fin n → ℝ) :
    rect l r = (EuclideanSpace.measurableEquiv (Fin n)) ⁻¹' Icc l r := by
  ext x
  exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩

theorem rect_compact (l r : Fin n → ℝ) : IsCompact (rect l r) := by
  have he : rect l r = (EuclideanSpace.equiv (Fin n) ℝ).symm '' Icc l r := by
    rw [rect_eq]
    change (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' Icc l r = _
    ext x
    exact ⟨fun h => ⟨(EuclideanSpace.equiv (Fin n) ℝ) x,h,
      (EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply x⟩,by
        rintro ⟨y,hy,rfl⟩
        rw [mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
        exact hy⟩
  rw [he]
  exact isCompact_Icc.image (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

theorem rect_vol {l r : Fin n → ℝ} (h : l ≤ r) :
    volume.real (rect l r) = ∏ i, (r i - l i) := by
  rw [rect_eq]
  exact ((EuclideanSpace.volume_preserving_measurableEquiv (Fin n)).measureReal_preimage
    measurableSet_Icc.nullMeasurableSet).trans (Real.volume_Icc_pi_toReal h)

theorem box_compact (m : ℕ) (c t : ℝ) : IsCompact (box m c t) :=
  rect_compact (fun _ => 0) (side m c t)

theorem box_vol (m : ℕ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    volume.real (box m c t) = (t+c) * t^m := by
  change volume.real (rect (fun _ => 0) (side m c t)) = _
  rw [rect_vol (fun i => side_nn hc ht i),Fin.prod_univ_succ]
  simp [side]

theorem mix {z : Space (m+1)} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hx : x ∈ box m c u) (hz : z ∈ box m c v) :
    a • x + b • z ∈ box m c (a*u+b*v) := by
  intro i
  change a*x i+b*z i ∈ Icc (0:ℝ) (side m c (a*u+b*v) i)
  refine ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hz i).1),?_⟩
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
    (mul_le_mul_of_nonneg_left (hz i).2 hb))
  unfold side
  split
  · apply le_of_eq
    linear_combination c * he
  exact le_rfl

end Planar.HB
