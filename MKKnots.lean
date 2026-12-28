import MTCurvature
import MKAssemble

/-! The knot count follows by combining curvature duality, Rolle and the finite atomic expansion. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

theorem count_knots (hd : Dom I) (h : Adm I R) (hr : ∀ t ∈ I, 0 < R t)
    (hg : ContinuousOn g I) (hi : IntegrableOn (fun t => (1+t)*|g t|) I)
    (hz : Zeros I g k) (hd1 : ∀ S, Adm I S → 0 ≤ ∫ t in I, g t*S t)
    (hd2 : (∫ t in I, g t*R t) = 0) :
    ∃ j b, Spline I R j b ∧ j ≤ k := by
  obtain ⟨_,_,_,ha,hb,ha',hb',hm,he⟩ := curvature_dual hd h hg hi hd1 hd2
  exact counted_expansion hd hr hg hi hz hd1 ha hb ha' hb' hm he

end Planar.MT

