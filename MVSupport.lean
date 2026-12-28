import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Measure

/-! A closed-cone argument can be avoided by separating the convex set
of first variations itself. We treat the lower-dimensional case by
separating from its affine span. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Planar.MT.Var
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem support {C : Set E} (hc : Convex ℝ C) (hz : 0 ∈ C) (h : 0 ∉ interior C) :
    ∃ g : E →L[ℝ] ℝ, g ≠ 0 ∧ ∀ x ∈ C, 0 ≤ g x := by
  by_cases hi : (interior C).Nonempty
  · obtain ⟨g,hg⟩ := geometric_hahn_banach_point_open hc.interior isOpen_interior h
    refine ⟨g,?_,?_⟩
    · obtain ⟨x,hx⟩ := hi
      intro e
      have hh := hg x hx
      simp [e] at hh
    have hs : interior C ⊆ {x | 0 ≤ g x} := by
      intro x hx
      simpa only [map_zero,mem_setOf_eq] using (hg x hx).le
    have hh := closure_minimal hs (isClosed_le continuous_const g.continuous)
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi] at hh
    exact fun _ hx => hh (subset_closure hx)
  let A := affineSpan ℝ C
  obtain ⟨x,hx⟩ : ∃ x, x ∉ (A : Set E) := by
    by_contra! hx
    exact hi (hc.interior_nonempty_iff_affineSpan_eq_top.mpr
      (top_unique fun x _ => hx x))
  obtain ⟨g,u,hg,hu⟩ := geometric_hahn_banach_point_closed A.convex
    A.closed_of_finiteDimensional hx
  have h0 : (0 : E) ∈ A := subset_affineSpan ℝ C hz
  refine ⟨g,?_,?_⟩
  · intro e
    have hh := hg.trans (hu 0 h0)
    simp [e] at hh
  intro y hy
  by_contra! hn
  have hs : (u / g y) • y ∈ A := by
    simpa using A.smul_vsub_vadd_mem (u/g y) (subset_affineSpan ℝ C hy) h0 h0
  have hh := hu _ hs
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn.ne] at hh
  exact lt_irrefl _ hh

end Planar.MT.Var
