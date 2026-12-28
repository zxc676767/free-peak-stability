import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set
namespace Planar.BCL
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The distance from a convex set in a possibly asymmetric, degenerate
gauge is witnessed by a linear functional dominated by that gauge. -/
theorem support {N : E → ℝ} (hn : ∀ x, 0≤N x) (hc : Continuous N)
    (hm : ∀ r : ℝ, 0≤r → ∀ x, N (r • x)=r*N x) (ha : ∀ x y, N (x+y)≤N x+N y)
    {S : Set E} (hs : Convex ℝ S) {d : ℝ} (hd : ∀ x∈S, d≤N x) :
    ∃ L : E →L[ℝ] ℝ, (∀ x, L x ≤ N x) ∧ ∀ x∈S, d ≤ L x := by
  rcases le_or_gt d 0 with h|h
  · exact ⟨0,fun x => hn x,fun _ _ => h⟩
  let U := {x | N x < d}
  have ho : IsOpen U := isOpen_lt hc continuous_const
  have hv : Convex ℝ U := by
    intro x hx y hy a b ha' hb hab
    change N x < d at hx
    change N y < d at hy
    apply lt_of_le_of_lt (ha (a • x) (b • y))
    rw [hm _ ha',hm _ hb]
    have hh : a*d+b*d=d := by rw [←add_mul,hab,one_mul]
    refine lt_of_lt_of_eq ?_ hh
    rcases ha'.eq_or_lt with h₀|h₀
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le ha')
        (mul_lt_mul_of_pos_left hy (by linarith only [h₀,hab]))
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h₀)
      (mul_le_mul_of_nonneg_left hy.le hb)
  have hj : Disjoint U S := Set.disjoint_left.mpr fun x hx hy => not_lt_of_ge (hd x hy) hx
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_open hv ho hs hj
  have hz : (0:E)∈U := by
    have h₀ := hm 0 le_rfl (0:E)
    simp only [zero_smul,zero_mul] at h₀
    exact h₀.trans_lt h
  have hp : 0<u := by simpa using hf _ hz
  let L : E →L[ℝ] ℝ := (d/u) • f
  have he (x) : L x = d/u*f x := rfl
  refine ⟨L,?_,?_⟩
  · intro x
    by_contra! h'
    have ht := (hn x).trans_lt h'
    have hh : (d/L x) • x ∈ U := by
      change N _<d
      rw [hm _ (div_pos h ht).le,div_mul_eq_mul_div,div_lt_iff₀ ht]
      exact mul_lt_mul_of_pos_left h' h
    have hu' := hf _ hh
    rw [map_smul,smul_eq_mul,div_mul_eq_mul_div,div_lt_iff₀ ht,he,←mul_assoc,
      mul_div_cancel₀ _ hp.ne'] at hu'
    exact lt_irrefl _ hu'
  intro x hx
  rw [he,div_mul_eq_mul_div,le_div_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (hu x hx) h.le

end Planar.BCL