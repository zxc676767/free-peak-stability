import BPParameters

/-! Existence and uniqueness of both cutoffs throughout the open mean range. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

theorem low_param (hs : 0 < 1+(n:ℝ)*s) (hm : m ∈ Ioo 0 (Center.mu n s)) :
    ∃ t ∈ Ioo (0:ℝ) 1, avg n (flat s t) = m := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one (flat_avg hs)
    (show m ∈ Icc _ _ by rw [flat_unit,flat_T hs];exact ⟨hm.1.le,hm.2.le⟩)
  dsimp only at he
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,he⟩
  · intro h
    rw [← h,flat_unit] at he
    exact hm.1.ne he
  · intro h
    rw [h,flat_T hs] at he
    exact hm.2.ne' he

theorem high_param (hs : 0 < 1+(n:ℝ)*s) (hm : m ∈ Ioo 0 (Center.mu n s)) :
    ∃ t ∈ Ioo (0:ℝ) 1, avg n (blend s 1 t) = m := by
  have hc := shift_avg hs (show (1:ℝ) ∈ J from ⟨zero_le_one,le_rfl⟩)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hc
    (show m ∈ Icc _ _ by rw [blend_one,unit_avg,blend_zero,flat_T hs];exact ⟨hm.1.le,hm.2.le⟩)
  dsimp only at he
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,he⟩
  · intro h
    rw [← h,blend_zero,flat_T hs] at he
    exact hm.2.ne' he
  · intro h
    rw [h,blend_one,unit_avg] at he
    exact hm.1.ne he

theorem cutoff_lt (hs : 0 < 1+(n:ℝ)*s) (ha : 0 < a)
    (hm : avg n (low s a) < Center.mu n s) : s*a < 1 := by
  by_contra! h
  rw [ceases ha h,ref_avg hs] at hm
  exact lt_irrefl _ hm

theorem low_unique (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (ha : 0 < a) (hb : 0 < b) (he : avg n (low s a) = avg n (low s b))
    (ha' : s*a < 1) (hb' : s*b < 1) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim ((low_strict hn hs ha ha' h).ne he)
  · exact h
  · exact False.elim ((low_strict hn hs hb hb' h).ne' he)

theorem high_unique (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : avg n (high s a) = avg n (high s b)) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim ((high_strict hn hs ha h).ne' he)
  · exact h
  · exact False.elim ((high_strict hn hs hb h).ne he)

theorem low_match (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : m ∈ Ioo 0 (Center.mu n s)) :
    ∃! a, (0 < a ∧ s*a < 1) ∧ avg n (low s a) = m := by
  obtain ⟨t,ht,he⟩ := low_param hs hm
  rw [flat_avg_eq n s ht] at he
  have ha := inflate_pos ht
  have hsa := cutoff_lt hs ha (he.trans_lt hm.2)
  exact ⟨inflate t,⟨⟨ha,hsa⟩,he⟩,fun b hb =>
    low_unique hn hs hb.1.1 ha (hb.2.trans he.symm) hb.1.2 hsa⟩

theorem high_match (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : m ∈ Ioo 0 (Center.mu n s)) :
    ∃! c, 0 < c ∧ avg n (high s c) = m := by
  obtain ⟨t,ht,he⟩ := high_param hs hm
  rw [shift_avg_eq n s ht.2] at he
  have hc := inflate_pos ht
  exact ⟨inflate t,⟨hc,he⟩,fun d hd => high_unique hn hs hd.1.le hc.le (hd.2.trans he.symm)⟩

end Planar.BP

