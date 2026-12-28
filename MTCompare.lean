import MSSign
import MTSlice

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


variable {m : ℕ → ℝ} {j : ℕ} {b : Bool}
theorem compare_fiber (h : System I n w η k) (hS : S ∈ fiber I n w η k m)
    (hs : Spline I S j b) (hj : j ≤ k) :
    (∀ R ∈ fiber I n w η k m, ¬ EqOn R S I →
      j = k ∧ mom I n w (η k) S < mom I n w (η k) R) ∨
    (∀ R ∈ fiber I n w η k m, ¬ EqOn R S I →
      j = k ∧ mom I n w (η k) R < mom I n w (η k) S) := by
  obtain ⟨o,hd⟩ := sign h
  by_cases hb : b = o
  · left
    intro R hR hn
    simpa only [if_pos hb] using hd hR.1 hS.1 hs hj hn
      (fun i hi => (hR.2 i hi).trans (hS.2 i hi).symm)
  right
  intro R hR hn
  simpa only [if_neg hb] using hd hR.1 hS.1 hs hj hn
    (fun i hi => (hR.2 i hi).trans (hS.2 i hi).symm)

theorem low_unique (h : System I n w η k) (hS : S ∈ fiber I n w η k m)
    (hs : Spline I S j b) (hj : j < k) :
    ∀ R ∈ fiber I n w η k m, EqOn R S I := by
  intro R hR
  by_contra hn
  rcases compare_fiber h hS hs hj.le with e|e <;> exact hj.ne (e R hR hn).1

theorem spline_unique (h : System I n w η k) (hS : S ∈ fiber I n w η k m)
    (hs : Spline I S j b) (hj : j ≤ k) (hR : R ∈ fiber I n w η k m) :
    mom I n w (η k) R = mom I n w (η k) S ↔ EqOn R S I := by
  refine ⟨fun he => ?_,fun he => mom_congr h he k⟩
  by_contra hn
  rcases compare_fiber h hS hs hj with e|e
  · exact (e R hR hn).2.ne he.symm
  exact (e R hR hn).2.ne he

theorem spline_endpoint (h : System I n w η k) (hS : S ∈ fiber I n w η k m)
    (hs : Spline I S j b) (hj : j ≤ k) :
    IsLeast (values I n w η k m) (mom I n w (η k) S) ∨
    IsGreatest (values I n w η k m) (mom I n w (η k) S) := by
  rcases compare_fiber h hS hs hj with e|e
  · refine Or.inl ⟨⟨S,hS,rfl⟩,?_⟩
    rintro _ ⟨R,hR,rfl⟩
    by_cases hh : EqOn R S I
    · exact (mom_congr h hh k).ge
    exact (e R hR hh).2.le
  refine Or.inr ⟨⟨S,hS,rfl⟩,?_⟩
  rintro _ ⟨R,hR,rfl⟩
  by_cases hh : EqOn R S I
  · exact (mom_congr h hh k).le
  exact (e R hR hh).2.le

end Planar.MT
