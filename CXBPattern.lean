import CXBMean

/-! Isolate the two separators. Equal mass and mean rule out any
unbounded final negative interval unless the difference vanishes a.e. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.CX

variable {D : ℝ → ℝ} {a b u c : ℝ}

theorem Balanced.pattern {d : ℝ} (h : Balanced D) (hd : 0 ≤ d)
    (hl : ∀ t < d, 0 ≤ D t) (hp : ∀ t ∈ Ioo (0:ℝ) d, 0 < D t)
    (hmid : ∀ x y z : ℝ, d < x → x < y → y < z → D x < 0 → D z < 0 → D y < 0)
    (ht : ∀ x y z : ℝ, d < x → x < y → y < z → D x < 0 → 0 ≤ D y →
      Real.exp y * D y ≤ Real.exp z * D z)
    (hd0 : 0 ≤ D d) :
    (d = 0 ∧ D =ᵐ[volume] 0) ∨ ∃ a b, d ≤ a ∧ Pattern D a b := by
  by_cases hzero : D =ᵐ[volume] 0
  · refine Or.inl ⟨?_,hzero⟩
    by_contra hne
    have hs : 0 < volume (Ioo (0:ℝ) d) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos, sub_zero]
      exact lt_of_le_of_ne hd (Ne.symm hne)
    exact hs.ne' (measure_mono_null (fun t ht' => (hp t ht').ne') (ae_iff.mp hzero))
  let S := {x : ℝ | d < x ∧ D x < 0}
  have negD (x : ℝ) (hx : D x < 0) : x ∈ S := by
    refine ⟨?_,hx⟩
    rcases lt_trichotomy x d with hx'|rfl|hx'
    · exact False.elim (not_lt_of_ge (hl x hx') hx)
    · exact False.elim (not_lt_of_ge hd0 hx)
    · exact hx'
  have hn : S.Nonempty := by
    by_contra hn
    have hpos : 0 ≤ D := fun t => le_of_not_gt (fun ht => hn ⟨t, negD _ ht⟩)
    exact hzero ((integral_eq_zero_iff_of_nonneg hpos h.int).mp h.mass)
  have hb : BddBelow S := ⟨d,fun _ ht' => ht'.1.le⟩
  have ha : d ≤ sInf S := le_csInf hn (fun _ ht' => ht'.1.le)
  have hleft : ∀ t < sInf S, 0 ≤ D t := fun t hlt =>
    le_of_not_gt (fun hneg => not_le_of_gt hlt (csInf_le hb (negD t hneg)))
  have hB : BddAbove S := by
    by_contra hno
    apply hzero
    apply h.one_crossing hleft
    intro t ht'
    obtain ⟨x,hx,hxt⟩ := exists_lt_of_csInf_lt hn ht'
    obtain ⟨z,hz,htz⟩ := not_bddAbove_iff.mp hno t
    exact (hmid x t z hx.1 hxt htz hx.2 hz.2).le
  have hright : ∀ t > sSup S, 0 ≤ D t := fun t hgt =>
    le_of_not_gt (fun hneg => not_le_of_gt hgt (le_csSup hB (negD t hneg)))
  obtain ⟨x,hx⟩ := hn
  have hab := (csInf_le hb hx).trans (le_csSup hB hx)
  refine Or.inr ⟨sInf S,sSup S,ha,hab,hleft,?_,hright,?_⟩
  · intro t ht'
    obtain ⟨y,hy,hyt⟩ := exists_lt_of_csInf_lt ⟨x,hx⟩ ht'.1
    obtain ⟨z,hz,htz⟩ := exists_lt_of_lt_csSup ⟨x,hx⟩ ht'.2
    exact (hmid y t z hy.1 hyt htz hy.2 hz.2).le
  · intro y hy z _ hyz
    rcases hyz.eq_or_lt with rfl|hyz
    · exact le_rfl
    exact ht x y z hx.1 ((le_csSup hB hx).trans_lt hy) hyz hx.2 (hright y hy)

end Planar.CX

