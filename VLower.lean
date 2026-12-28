import VLimits

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε : ℝ} {f : Space n → ℝ}


theorem realizing (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (h : FlatScale n s) (hm : 0 < m) {a : ℝ} (ha : a < constant n s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ f : Space n → ℝ, Law s f ∧ M f = m ∧
      errorV s f = ε ∧ a < TD.dist s f / root n ε := by
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((normalized hn hs h).2.eventually (eventually_gt_nhds ha))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (eventually_lt_nhds (gap_pos hn hs hb))] with ε hε he
  have hp : 0 < ε := hε
  have hl : ε < gap n s b := he
  obtain ⟨c,hc,heq⟩ := intermediate_value_Icc hb.le
    ((gap_continuous hs).mono (Icc_subset_Ici_self (a:=0) (b:=b)))
    (show ε ∈ Icc (gap n s 0) (gap n s b) by rw [gap_zero hs];exact ⟨hp.le,hl.le⟩)
  have hc' : c ∈ Ioo 0 b := by
    refine ⟨lt_of_le_of_ne hc.1 ?_,lt_of_le_of_ne hc.2 ?_⟩
    · rintro rfl
      rw [gap_zero hs] at heq
      exact hp.ne heq
    rintro rfl
    exact hl.ne heq.symm
  obtain ⟨f,hf,hM,hF,_,hv⟩ := BL.realize hn hs hm (high_arc s hc.1)
  refine ⟨f,hf,hM,?_,?_⟩
  · rw [errorV,hv];exact heq
  rw [flat_dist hf hn hs hF,← heq]
  exact hb' hc'

end Planar.V
