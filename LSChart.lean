import LSBox
noncomputable section
open MeasureTheory Set Filter Metric Module
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LS
open Dimension
variable {n : ℕ} {A B C : Set (Space n)} {x y z : Space n} {r : ℝ}

abbrev Map (n : ℕ) := Space n ≃L[ℝ] Space n
theorem fit (hn : 0<n) (hc : IsCompact C) (hv : Convex ℝ C) (h0 : (0:Space n)∈interior C) :
    ∃ e : Map n, box n ⊆ e '' C ∧ e '' C ⊆ closedBall 0 (n:ℝ) := by
  obtain ⟨b,hb,hw⟩ := extremal_basis hc h0
  let u := frame n
  let e := (b.equivFun.trans u.equivFun.symm).toContinuousLinearEquiv
  have he (x) (i) : u.coord i (e x) = b.coord i x := by
    change u.equivFun (u.equivFun.symm (b.equivFun x)) i = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨e,box_in hn (hv.linear_image e.toLinearEquiv.toLinearMap)
    ⟨0,interior_subset h0,map_zero e⟩ ?_,?_⟩
  · intro i
    refine ⟨b i,hb i,?_⟩
    apply u.ext_elem_iff.mpr
    intro j
    change u.coord j (e (b i)) = u.coord j (u i)
    rw [he]
    simp
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  apply coord_norm
  intro i
  change |u.coord i (e x)| ≤ 1
  rw [he]
  exact hw x hx i

end Planar.LS
