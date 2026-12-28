import KGMeasurable

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KG
variable {A B : Set E} {a b t u v x y z r : ℝ}

theorem Strip.area (P : Strip A) :
    (∫ t in Icc (0:ℝ) 1, P.hi t+P.lo t)*P.width=volume.real A := by
  have he : EqOn (fun t => P.hi t+P.lo t)
      (fun t => length A (P.left+P.width*t)) (Icc (0:ℝ) 1) := by
    intro t ht
    have hx : Prod.mk (P.left+P.width*t) ⁻¹' A = Icc (-P.lo t) (P.hi t) :=
      Set.ext (P.slice t ht)
    dsimp only [length]
    rw [hx,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr (P.edge t ht)),sub_neg_eq_add]
  rw [setIntegral_congr_fun measurableSet_Icc he]
  exact (area_on P.compact.measurableSet P.compact.measure_lt_top.ne P.pos P.support).2

/-- Every full-dimensional planar convex body has measurable, concave,
integrable normalized graphs even when its endpoint fibers are nontrivial. -/
def profile (hA : IsCompact A) (hc : Convex ℝ A) (hv : 0<volume.real A) : Profile A :=
  let P := Classical.choice (strip_exists hA hc hv)
  ⟨P.left,P.width,P.pos,P.hi,P.lo,hA,hc,P.support,P.edge,P.slice,P.concaveHi,P.concaveLo,
    P.regularHi.1,P.regularLo.1,P.regularHi.2,P.regularLo.2,P.area⟩

end Planar.KG
