import MTCompact
import MTBoundary

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


variable {m : ℕ → ℝ}

theorem slice_open (hR : R ∈ fiber I n w η k m)
    (hj : J I n w η k R ∈ interior (J I n w η k '' {S | Adm I S})) :
    mom I n w (η k) R ∈ interior (values I n w η k m) := by
  let F := fun (x : ℝ) (i : Fin (k+1)) => if i.val = k then x else J I n w η k R i
  have hc : Continuous F := by
    apply continuous_pi
    intro i
    unfold F
    split_ifs
    · exact continuous_id
    exact continuous_const
  have he : F (mom I n w (η k) R) = J I n w η k R := by
    ext i
    simp only [F,J]
    split_ifs with e
    · rw [e]
    rfl
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (mem_map.mp (hc.tendsto _ (show J I n w η k '' {S | Adm I S} ∈ 𝓝 (F (mom I n w (η k) R))
      by rw [he];exact mem_interior_iff_mem_nhds.mp hj))) ?_)
  rintro x ⟨S,hS,hx⟩
  refine ⟨S,⟨hS,?_⟩,?_⟩
  · intro i hi
    have e := congrFun hx ⟨i,by omega⟩
    simpa only [J,F,if_neg hi.ne,hR.2 i hi] using e
  simpa only [J,F,if_true] using congrFun hx ⟨k,Nat.lt_succ_self _⟩

theorem boundary_spline (h : System I n w η k) (hk : 0 < k) (hm : m 0 = 1)
    (hR : R ∈ fiber I n w η k m)
    (hb : mom I n w (η k) R ∉ interior (values I n w η k m)) :
    ∃ j b, Spline I R j b ∧ j ≤ k := by
  rcases regularity h hR.1 ((hR.2 0 hk).trans hm) with he|he
  · exact (hb (slice_open hR he.1)).elim
  exact he

theorem interior_or_low (h : System I n w η k) (hk : 0 < k) (hm : m 0 = 1)
    (hR : R ∈ fiber I n w η k m) :
    (interior (values I n w η k m)).Nonempty ∨ ∃ j b, Spline I R j b ∧ j < k := by
  have hn := (hR.2 0 hk).trans hm
  rcases regularity (h.restrict (Nat.sub_le k 1)) hR.1 hn with
    ⟨_,S,hs,hsc,he⟩ | ⟨j,b,hj,hb⟩
  · have hS : S ∈ fiber I n w η k m := by
      refine ⟨hs,fun i hi => ?_⟩
      exact (congrFun he ⟨i,by omega⟩).trans (hR.2 i hi)
    left
    refine ⟨mom I n w (η k) S,?_⟩
    by_contra hn'
    obtain ⟨j,b,hb,_⟩ := boundary_spline h hk hm hS hn'
    exact strict_not_spline h.dom hsc hb
  exact Or.inr ⟨j,b,hj,by omega⟩

end Planar.MT
