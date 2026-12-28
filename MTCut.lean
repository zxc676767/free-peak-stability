import MTCommon
import Mathlib.MeasureTheory.Integral.Layercake

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}

variable {d : ℝ → ℝ} {u t : ℝ}

structure Dec (I : Set ℝ) (d : ℝ → ℝ) : Prop where
  dom : Dom I
  nn : ∀ x ∈ I, 0 ≤ d x
  anti : AntitoneOn d I
  small : ∀ u > (0:ℝ), ∃ x ∈ I, d x < u

def sect (I : Set ℝ) (d : ℝ → ℝ) (u : ℝ) := {x ∈ I | 0 < u ∧ u < d x}
def cutoff (I : Set ℝ) (d : ℝ → ℝ) (u : ℝ) := sSup (sect I d u)

theorem Dec.bdd (h : Dec I d) (u : ℝ) : ∃ y ∈ I, ∀ x ∈ sect I d u, x ≤ y := by
  by_cases hu : 0 < u
  · obtain ⟨y,hy,he⟩ := h.small u hu
    exact ⟨y,hy,fun x hx => le_of_not_gt fun ht =>
      (not_lt.mpr (h.anti hy hx.1 ht.le)) (he.trans hx.2.2)⟩
  obtain ⟨y,hy⟩ := h.dom.nonempty
  exact ⟨y,hy,fun x hx => (hu hx.2.1).elim⟩

theorem Dec.cut_spec (h : Dec I d) (u : ℝ) :
    (cutoff I d u = 0 ∧ sect I d u = ∅) ∨ (cutoff I d u ∈ I ∧
      Ioo 0 (cutoff I d u) ⊆ sect I d u ∧ sect I d u ⊆ Ioc 0 (cutoff I d u)) := by
  rcases (sect I d u).eq_empty_or_nonempty with he|he
  · left; exact ⟨by rw [cutoff,he,Real.sSup_empty],he⟩
  obtain ⟨y,hy,hb⟩ := h.bdd u
  have hn : BddAbove (sect I d u) := ⟨y,hb⟩
  obtain ⟨x,hx⟩ := he
  right
  refine ⟨h.dom.lower hy ((h.dom.pos x hx.1).trans_le (le_csSup hn hx))
    (csSup_le ⟨x,hx⟩ hb),?_,fun t ht => ⟨h.dom.pos _ ht.1,le_csSup hn ht⟩⟩
  intro t ht
  obtain ⟨z,hz,htz⟩ := exists_lt_of_lt_csSup ⟨x,hx⟩ ht.2
  have hti := h.dom.lower hz.1 ht.1 htz.le
  exact ⟨hti,hz.2.1,hz.2.2.trans_le (h.anti hti hz.1 htz.le)⟩

theorem Dec.cut_nn (h : Dec I d) (u : ℝ) : 0 ≤ cutoff I d u := by
  rcases h.cut_spec u with h'|h'
  · exact h'.1.ge
  exact (h.dom.pos _ h'.1).le

theorem Dec.cut_meas (h : Dec I d) : Measurable (cutoff I d) := by
  apply measurable_of_Ioi
  intro a
  by_cases ha : a < 0
  · rw [eq_univ_of_forall (fun u => show u ∈ cutoff I d ⁻¹' Ioi a from ha.trans_le (h.cut_nn _))]
    exact MeasurableSet.univ
  apply IsOpen.measurableSet
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  change a < cutoff I d u at hu
  rcases h.cut_spec u with h'|h'
  · exact (ha (hu.trans_eq h'.1)).elim
  obtain ⟨v,hav,hv⟩ := exists_between hu
  have he := h'.2.1 (show v ∈ Ioo 0 (cutoff I d u) from ⟨(not_lt.mp ha).trans_lt hav,hv⟩)
  filter_upwards [Ioo_mem_nhds he.2.1 he.2.2] with w hw
  obtain ⟨y,_,hb⟩ := h.bdd w
  exact hav.trans_le (le_csSup (s:=sect I d w) ⟨y,hb⟩ (show v ∈ sect I d w from ⟨he.1,hw⟩))

end Planar.MT
