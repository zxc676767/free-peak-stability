import JSRoot

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


/-- Exact common-peak modulus, valid on a whole interval of positive budgets.
The root is the largest admissible small offset. No monotonicity hypothesis
on the variance gap is used. -/
theorem exact_common (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ b>0, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ d∈Ioo 0 b, V.gap n s d=ε ∧
      (∀ c ∈ Icc 0 b, V.gap n s c≤ε → c≤d) ∧
      (∀ f : Space n → ℝ, Law s f → V.errorV s f ≤ ε →
        TD.dist s f ≤ V.dist n s d ∧ (TD.dist s f = V.dist n s d ↔
          BL.ProfileOf f (BP.high s d))) ∧
      ∀ (P : ℝ → Prop) (m : ℝ), 0<m → P m →
        IsGreatest (V.attainable n s ε P) (V.dist n s d) ∧
        V.modulus n s ε P = V.dist n s d := by
  obtain ⟨A,hA,η,hη,hlin⟩ := local_linear hn hs
  obtain ⟨r,hr,hslope⟩ := strict_growth hn hs (A/2)
  obtain ⟨w,hw,hw'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((V.flat_limit hn hs).2.2.eventually (eventually_gt_nhds (V.peak_pos hn hs)))
  let b := min (r/2) w
  have hb : 0<b := lt_min (half_pos hr) hw
  obtain ⟨q,hq,hmatch⟩ := V.local_match hn hs hb
  refine ⟨b,hb,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (eventually_lt_nhds (V.gap_pos hn hs hb)),mem_nhdsWithin_of_mem_nhds
    (eventually_lt_nhds hη),mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hq)]
    with ε he ht heη heq
  obtain ⟨d,hd,hd',hmax⟩ := last_root hs hb he ht
  have hpos : 0<V.dist n s d := by
    have hp : 0<V.dist n s d/d := hw' ⟨hd.1,hd.2.trans_le (min_le_right _ _)⟩
    exact (mul_pos hp hd.1).trans_eq (div_mul_cancel₀ _ hd.1.ne')
  have hbd (f : Space n → ℝ) (hf : Law s f) (hv : V.errorV s f ≤ ε) :
      TD.dist s f ≤ V.dist n s d ∧ (TD.dist s f = V.dist n s d ↔
        BL.ProfileOf f (BP.high s d)) := by
    have hw'' : BL.ProfileOf f (BP.high s d) → TD.dist s f = V.dist n s d :=
      V.flat_dist hf hn hs
    by_cases h : BL.ProfileOf f (BP.high s d)
    · exact ⟨(hw'' h).le,iff_of_true (hw'' h) h⟩
    suffices hl : TD.dist s f < V.dist n s d from ⟨hl.le,iff_of_false hl.ne h⟩
    have hv' : 0≤V.errorV s f := sub_nonneg.mpr (hf.var_sharp hn hs).1
    rcases hv'.eq_or_lt with hz|hz
    · rwa [(V.zero_dist hf hn hs).mpr hz.symm]
    obtain ⟨c,hc,hm,hg⟩ := hmatch f hf hz (hv.trans_lt heq)
    have hcd := hmax c ⟨hc.1.le,hc.2.le⟩ (hg.trans hv)
    rcases hcd.eq_or_lt with h'|h'
    · subst c
      exact (h (profile_if hn hs hf hd.1 hm (hv.trans_eq hd'.symm))).elim
    have hi := hslope c d hc.1 h' (hd.2.trans_le ((min_le_left _ _).trans (half_le_self hr.le)))
    have hh := hlin f c hf hc.1 hm (hv.trans_lt heη)
    have ht' := hh.2.2.1.trans hh.2.2.2
    refine lt_of_le_of_lt (V.model_triangle hf hn hs hc.1.le) ?_
    rw [hd'] at hi
    linarith only [ht',hi,mul_le_mul_of_nonneg_left hv hA.le]
  refine ⟨d,hd,hd',hmax,hbd,?_⟩
  intro P m hm hp
  obtain ⟨g,hg,hg',hpg,_,hvg⟩ := BL.realize hn hs hm (high_arc s hd.1.le)
  have hmax' : IsGreatest (V.attainable n s ε P) (V.dist n s d) := by
    refine ⟨⟨g,hg,hg'.symm ▸ hp,by rw [V.errorV,hvg,← V.gap,hd'],V.flat_dist hg hn hs hpg⟩,?_⟩
    rintro _ ⟨f,hf,_,hv,rfl⟩
    exact (hbd f hf hv).1
  exact ⟨hmax',hmax'.csSup_eq⟩

end Planar.JS
