import KGShift

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KG
variable {A B : Set E} {a b t u v x y z r : ℝ}

variable (P : Profile A) (Q : Profile B)

theorem shift_integrable (z : ℝ) :
    IntegrableOn (fun t =>
      |P.hi t-(z+(P.width/Q.width)*Q.hi t)| +
      |P.lo t-(-z+(P.width/Q.width)*Q.lo t)|) (Icc (0:ℝ) 1) := by
  have h (z : ℝ) : IntegrableOn (fun _ : ℝ => z) (Icc 0 1) :=
    integrableOn_const.mpr (Or.inr isCompact_Icc.measure_lt_top)
  exact (P.intHi.integrable.sub
    ((h z).integrable.add (Q.intHi.integrable.const_mul _))).abs.add
      (P.intLo.integrable.sub ((h (-z)).integrable.add (Q.intLo.integrable.const_mul _))).abs

/-- One-sided geometric comparison after matching horizontal ranges.
The vertical translation is entirely free. -/
theorem translated (z : ℝ) :
    volume.real (A \ ((fun p : E =>
      (P.left-(P.width/Q.width)*Q.left,z)+(P.width/Q.width) • p) '' B)) ≤
    P.width * ∫ t in Icc (0:ℝ) 1,
      |P.hi t-(z+(P.width/Q.width)*Q.hi t)| +
      |P.lo t-(-z+(P.width/Q.width)*Q.lo t)| := by
  let D := A \ (shift P Q z '' B)
  have hd : MeasurableSet D := P.compact.measurableSet.diff (shift_compact P Q z).measurableSet
  have hv : volume D ≠ ∞ := measure_ne_top_of_subset diff_subset P.compact.measure_lt_top.ne
  have hs (p : E) (hp : p∈D) := P.support p hp.1
  obtain ⟨hi,he⟩ := area_on hd hv P.pos hs
  have h : volume.real D = P.width * ∫ t in Icc (0:ℝ) 1, length D (P.left+P.width*t) :=
    he.symm.trans (mul_comm _ _)
  refine h.le.trans (mul_le_mul_of_nonneg_left ?_ P.pos.le)
  refine setIntegral_mono_on hi (shift_integrable P Q z) measurableSet_Icc ?_
  intro t ht
  have hx : Prod.mk (P.left+P.width*t) ⁻¹' A = Icc (-P.lo t) (P.hi t) :=
    Set.ext (P.slice t ht)
  dsimp only [length,D]
  rw [preimage_diff,hx,shift_slice P Q z ht]
  refine (interval_diff _ _ _ _).trans_eq ?_
  rw [neg_sub_neg,abs_sub_comm (-z+_)]

end Planar.KG
