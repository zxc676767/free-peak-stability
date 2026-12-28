import BPDepend

/-! A fixed-mean family of shifted truncations attaining every intermediate variance. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

theorem high_range (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hc : 0 < c) :
    avg n (high s c) ∈ Ioo 0 (Center.mu n s) := by
  constructor
  · rw [← unit_avg n]
    refine avg_strict (constant_arc s one_pos) (high_arc s hc.le) hn hs
      continuousOn_const (((T_continuous s).add continuous_const).continuousOn) ?_
      (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 2 by norm_num) ?_
    · intro x y _ hxy
      simp only [one_mul,high]
      exact add_le_add (T_strict s hxy).le le_rfl
    · simp only [one_mul,high]
      exact add_lt_add_right (T_strict s one_lt_two) _
  · have he : high s 0 = T s := by ext; simp [high]
    have h := high_strict hn hs le_rfl hc
    rwa [he,ref_avg hs] at h

theorem shift_match (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hb : b ∈ J) (hm : 0 < m) (hle : m ≤ avg n (flat s b)) :
    ∃! u, u ∈ J ∧ avg n (blend s b u) = m := by
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' zero_le_one (shift_avg hs hb)
    (show m ∈ Icc _ _ by rw [blend_one,unit_avg,blend_zero];exact ⟨hm.le,hle⟩)
  exact ⟨u,⟨hu,hu'⟩,fun v hv =>
    (shift_strict hn hs hb (hm.trans_le hle)).injOn hv.1 hu (hv.2.trans hu'.symm)⟩

theorem shift_path (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hm : m ∈ Ioo 0 (Center.mu n s)) (hb : b ∈ Ioo (0:ℝ) 1)
    (he : avg n (flat s b) = m) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc b 1) ∧ g b = 0 ∧ g 1 ∈ Ioo (0:ℝ) 1 ∧
      (∀ x ∈ Icc b 1, g x ∈ J ∧ avg n (blend s x (g x)) = m) ∧
      ContinuousOn (fun x => var n (blend s x (g x))) (Icc b 1) := by
  have hsub : Icc b 1 ⊆ J := Icc_subset_Icc hb.1.le le_rfl
  have hc : ContinuousOn (fun p : ℝ × ℝ => avg n (blend s p.1 p.2) - m)
      ((Icc b 1) ×ˢ J) := ((blend_avg hs).sub continuousOn_const).mono
    (fun _ hp => ⟨hsub hp.1,hp.2⟩)
  have hx (x : ℝ) (hx : x ∈ Icc b 1) : m ≤ avg n (flat s x) :=
    he.symm.trans_le (flat_inc hs hb hx)
  have hu : ∀ x ∈ Icc b 1, ∃! u, u ∈ J ∧ avg n (blend s x u) = m :=
    fun _ h => shift_match hn hs (hsub h) hm.1 (hx _ h)
  obtain ⟨g,hg,hg'⟩ := compact_unique hc (by simpa only [sub_eq_zero] using hu)
  simp only [sub_eq_zero] at hg'
  have hb' : b ∈ Icc b 1 := ⟨le_rfl,hb.2.le⟩
  have h₁ : (1:ℝ) ∈ Icc b 1 := ⟨hb.2.le,le_rfl⟩
  refine ⟨g,hg,(hu _ hb').unique (hg' _ hb') ⟨⟨le_rfl,zero_le_one⟩,?_⟩,
    blend_mem hs hm (hg' _ h₁).1 (hg' _ h₁).2,hg',?_⟩
  · rw [blend_zero,he]
  exact (blend_var hs).comp (f:=fun x => (x,g x)) (continuousOn_id.prodMk hg)
    (fun x h => ⟨hsub h,(hg' x h).1⟩)

theorem continuous_path (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : 0 < a) (hc : 0 < c)
    (ha' : avg n (low s a) = m) (hc' : avg n (high s c) = m) :
    ∃ b ∈ Ioo (0:ℝ) 1, ∃ g : ℝ → ℝ, ContinuousOn g (Icc b 1) ∧
      (∀ x ∈ Icc b 1, Arc s (blend s x (g x)) ∧ avg n (blend s x (g x)) = m) ∧
      ContinuousOn (fun x => var n (blend s x (g x))) (Icc b 1) ∧
      var n (blend s b (g b)) = var n (low s a) ∧
      var n (blend s 1 (g 1)) = var n (high s c) := by
  have hm := high_range hn hs hc
  rw [hc'] at hm
  obtain ⟨b,hb,he⟩ := low_param hs hm
  obtain ⟨g,hg,hg0,hg1,hm',hv⟩ := shift_path hn hs hm hb he
  refine ⟨b,hb,g,hg,fun x hx => ⟨blend_arc s ⟨hb.1.le.trans hx.1,hx.2⟩ (hm' x hx).1,
    (hm' x hx).2⟩,hv,?_,?_⟩
  · rw [flat_avg_eq n s hb] at he
    have haa := inflate_pos hb
    have eq := low_unique hn hs haa ha (he.trans ha'.symm)
      (cutoff_lt hs haa (he.trans_lt hm.2)) (cutoff_lt hs ha (ha'.trans_lt hm.2))
    rw [hg0,blend_zero,flat_var_eq n s hb,eq]
  · have hg' := (hm' 1 ⟨hb.2.le,le_rfl⟩).2
    rw [shift_avg_eq n s hg1.2] at hg'
    have eq := high_unique hn hs (inflate_pos hg1).le hc.le (hg'.trans hc'.symm)
    rw [shift_var_eq n s hg1.2,eq]

theorem intermediate (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : 0 < a) (hc : 0 < c)
    (ha' : avg n (low s a) = m) (hc' : avg n (high s c) = m)
    (hv : v ∈ Icc (var n (low s a)) (var n (high s c))) :
    ∃ F, Arc s F ∧ avg n F = m ∧ var n F = v := by
  obtain ⟨b,hb,g,_,hg,hcont,hlo,hhi⟩ := continuous_path hn hs ha hc ha' hc'
  rw [← hlo,← hhi] at hv
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hb.2.le hcont hv
  exact ⟨_,(hg x hx).1,(hg x hx).2,he⟩

end Planar.BP

