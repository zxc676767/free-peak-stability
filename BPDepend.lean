import BPInverse
import BPMatch

/-! The unique matching parameters depend continuously on the target mean. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

theorem flat_mem (hs : 0 < 1+(n:ℝ)*s) (hm : m ∈ Ioo 0 (Center.mu n s))
    (hb : b ∈ J) (he : avg n (flat s b) = m) : b ∈ Ioo (0:ℝ) 1 := by
  refine ⟨hb.1.lt_of_ne ?_,hb.2.lt_of_ne ?_⟩
  · intro h
    rw [← h,flat_unit] at he
    exact hm.1.ne he
  · intro h
    rw [h,flat_T hs] at he
    exact hm.2.ne' he

theorem blend_mem (hs : 0 < 1+(n:ℝ)*s) (hm : m ∈ Ioo 0 (Center.mu n s))
    (hu : u ∈ J) (he : avg n (blend s 1 u) = m) : u ∈ Ioo (0:ℝ) 1 := by
  refine ⟨hu.1.lt_of_ne ?_,hu.2.lt_of_ne ?_⟩
  · intro h
    rw [← h,blend_zero,flat_T hs] at he
    exact hm.2.ne' he
  · intro h
    rw [h,blend_one,unit_avg] at he
    exact hm.1.ne he

theorem flat_unique (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : m ∈ Ioo 0 (Center.mu n s)) :
    ∃! t, t ∈ J ∧ avg n (flat s t) = m := by
  obtain ⟨x,hx,he⟩ := low_param hs hm
  refine ⟨x,⟨⟨hx.1.le,hx.2.le⟩,he⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  have h := flat_mem hs hm hy hy'
  apply inflate_inj h hx
  rw [flat_avg_eq n s h] at hy'
  rw [flat_avg_eq n s hx] at he
  exact low_unique hn hs (inflate_pos h) (inflate_pos hx) (hy'.trans he.symm)
    (cutoff_lt hs (inflate_pos h) (hy'.trans_lt hm.2))
    (cutoff_lt hs (inflate_pos hx) (he.trans_lt hm.2))

theorem blend_unique (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : m ∈ Ioo 0 (Center.mu n s)) :
    ∃! u, u ∈ J ∧ avg n (blend s 1 u) = m := by
  obtain ⟨u,hu,he⟩ := high_param hs hm
  refine ⟨u,⟨⟨hu.1.le,hu.2.le⟩,he⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  have hl := hm.1.trans hm.2
  rw [← flat_T hs] at hl
  exact (shift_strict hn hs ⟨zero_le_one,le_rfl⟩ hl).injOn hy
    ⟨hu.1.le,hu.2.le⟩ (hy'.trans he.symm)

theorem low_continuous (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    ∃ a : ℝ → ℝ, ContinuousOn a (Ioo 0 (Center.mu n s)) ∧
      ∀ m ∈ Ioo 0 (Center.mu n s), (0 < a m ∧ s*a m < 1) ∧ avg n (low s (a m)) = m := by
  obtain ⟨g,hg,he⟩ := compact_inverse (flat_avg hs) (S:=Ioo 0 (Center.mu n s))
    (fun _ hm => flat_unique hn hs hm)
  have h₁ : ∀ m ∈ Ioo 0 (Center.mu n s), g m ∈ Ioo (0:ℝ) 1 :=
    fun _ hm => flat_mem hs hm (he _ hm).1 (he _ hm).2
  refine ⟨inflate ∘ g,inflate_comp hg h₁,fun m hm => ?_⟩
  have e : avg n (low s (inflate (g m))) = m :=
    (flat_avg_eq n s (h₁ _ hm)).symm.trans (he _ hm).2
  have ha := inflate_pos (h₁ _ hm)
  exact ⟨⟨ha,cutoff_lt hs ha (e.trans_lt hm.2)⟩,e⟩

theorem high_continuous (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    ∃ c : ℝ → ℝ, ContinuousOn c (Ioo 0 (Center.mu n s)) ∧
      ∀ m ∈ Ioo 0 (Center.mu n s), 0 < c m ∧ avg n (high s (c m)) = m := by
  obtain ⟨g,hg,he⟩ := compact_inverse (shift_avg hs ⟨zero_le_one,le_rfl⟩)
    (S:=Ioo 0 (Center.mu n s)) (fun _ hm => blend_unique hn hs hm)
  have h₁ : ∀ m ∈ Ioo 0 (Center.mu n s), g m ∈ Ioo (0:ℝ) 1 :=
    fun _ hm => blend_mem hs hm (he _ hm).1 (he _ hm).2
  refine ⟨inflate ∘ g,inflate_comp hg h₁,fun m hm => ?_⟩
  exact ⟨inflate_pos (h₁ _ hm),(shift_avg_eq n s (h₁ _ hm).2).symm.trans (he _ hm).2⟩

end Planar.BP

