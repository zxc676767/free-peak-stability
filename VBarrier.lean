import VEquality

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε : ℝ} {f : Space n → ℝ}


def barrier (n : ℕ) (s d : ℝ) :=
  ∫ y, lower d (Center.W n s y) ∂Center.cube n

theorem barrier_mono (hs : 0 < 1+(n:ℝ)*s) : Monotone (barrier n s) := by
  intro a b hab
  have h := fun x => (side_integrals (W_integrable hs) (W_second_integrable hs) x).2.1
  apply integral_mono (h a) (h b)
  intro t
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right hab _) le_rfl) 2

theorem barrier_both (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hd : 0 < d) (he : BL.mean f + d = Center.mu n s) :
    0 < barrier n s d ∧ barrier n s d ≤ errorV s f := by
  obtain ⟨hl,h₁,h₂⟩ := h.variance hn hs d hd he
  exact ⟨lt_of_lt_of_le hl h₁,h₂⟩

theorem local_match (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hc : 0 < c) :
    ∃ δ > 0, ∀ f : Space n → ℝ, Law s f → 0 < errorV s f → errorV s f < δ →
      ∃ t ∈ Ioo 0 c, BL.mean f = avg n (BP.high s t) ∧ gap n s t ≤ errorV s f := by
  have hm := high_range hn hs hc
  obtain ⟨g,hg,_,_,hg',_⟩ := BL.realize hn hs one_pos (high_arc s hc.le)
  have hd : 0 < loss n s c := sub_pos.mpr hm.2
  have hb := (barrier_both hg hn hs hd (by rw [hg',loss];ring)).1
  refine ⟨_,hb,?_⟩
  intro f hf hp hl
  have h1 : BL.mean f < Center.mu n s := by
    exact lt_of_le_of_ne (hf.moments hn hs).2.2 (fun e => hp.ne
      (sub_eq_zero.mpr ((hf.var_sharp hn hs).2.mpr e).symm).symm)
  have h2 : avg n (BP.high s c) < BL.mean f := by
    by_contra! e
    have he := barrier_both hf hn hs (sub_pos.mpr h1) (by ring)
    exact not_le.mpr hl ((barrier_mono hs (sub_le_sub_left e _)).trans he.2)
  have hfm : BL.mean f ∈ Ioo 0 (Center.mu n s) := ⟨hm.1.trans h2,h1⟩
  obtain ⟨t,⟨ht,he⟩,_⟩ := high_match hn hs hfm
  have he' : t < c := by
    by_contra! r
    rcases r.eq_or_lt with e|e
    · exact h2.ne (by rw [e,he])
    exact h2.asymm (he.symm.trans_lt (high_strict hn hs hc.le e))
  obtain ⟨a,⟨⟨ha,_⟩,ha'⟩,_⟩ := low_match hn hs hfm
  obtain ⟨l,u,_,hu,hu'⟩ := BL.extremal hn hs one_pos ha ht ha' he
  refine ⟨t,⟨ht,he'⟩,he.symm,sub_le_sub_left ?_ _⟩
  exact (hu'.1 f hf rfl).2.le.trans_eq hu.2.2.2.2

end Planar.V
