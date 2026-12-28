import LXResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Classical
namespace Planar.LX
attribute [local instance] LB.unit_prob
variable {s a : ℝ} {U W : ℝ → ℝ}

theorem objective_cont (hs : 0<1+2*s) (hu : LB.QData s U W) :
    ContinuousOn (FG.objective U W) (Ioo (-1:ℝ) 1) := by
  letI := LB.ν_prob hs
  obtain ⟨⟨_,hf⟩,⟨_,hl⟩⟩ := hu
  have ho := FG.objective_strict hf.strict hl.strict
    (fun x hx => (hf.bounds x hx).1) (fun x hx => (hl.bounds x hx).1)
  simpa only [interior_Icc] using ho.concaveOn.continuousOn_interior

/-- Near-maximal quantile parameters converge to the unique peak.
The two one-sided caps first keep the parameters away from the endpoints.
Only interior continuity is used. -/
theorem peak_tends (hs : 0<1+2*s) (hu : LB.QData s U W) (ha : Peak U W a)
    (hun : ∀ b, Peak U W b → b=a) {c : ℕ → ℝ}
    (hc : ∀ᶠ i in atTop, c i∈Ioo (-1:ℝ) 1)
    (ht : Tendsto (fun i => FG.objective U W (c i)) atTop (𝓝 (FG.objective U W a))) :
    Tendsto c atTop (𝓝 a) := by
  have hcon := objective_cont hs hu
  letI := LB.ν_prob hs
  obtain ⟨⟨_,hf⟩,⟨_,hl⟩⟩ := hu
  let r := 1 - FG.objective U W a / 2
  have hr : r < 1 := sub_lt_self _ (half_pos ha.2.1)
  have hsub : Icc (-r) r ⊆ Ioo (-1:ℝ) 1 :=
    fun x hx => ⟨(neg_lt_neg hr).trans_le hx.1,hx.2.trans_lt hr⟩
  have hnear : ∀ᶠ i in atTop, c i ∈ Icc (-r) r := by
    filter_upwards [hc,ht.eventually_const_lt (half_lt_self ha.2.1)] with i hi hi'
    have h := Ioo_subset_Icc_self hi
    have h₁ : FG.objective U W (c i) ≤ 1 - c i := (min_le_left _ _).trans (hf.bounds _ h).2
    have h₂ : FG.objective U W (c i) ≤ 1 + c i := by
      refine (min_le_right _ _).trans ?_
      obtain ⟨hU,hU'⟩ := hf.bounds _ (FG.neg_mem h)
      obtain ⟨hW,hW'⟩ := hl.bounds _ (FG.neg_mem h)
      have he := Real.sqrt_le_sqrt (mul_le_mul hU' hW' hW (hU.trans hU'))
      rwa [← sq,Real.sqrt_sq (hU.trans hU'),sub_neg_eq_add] at he
    unfold r
    exact ⟨by linarith only [hi',h₂],by linarith only [hi',h₁]⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let D := Icc (-r) r \ ball a ε
  have hD : IsCompact D := isCompact_Icc.diff isOpen_ball
  by_cases hd : D.Nonempty
  · obtain ⟨b,hb,hmax⟩ := hD.exists_isMaxOn hd (hcon.mono (diff_subset.trans hsub))
    have hbi := hsub hb.1
    have hlt : FG.objective U W b < FG.objective U W a := by
      apply lt_of_le_of_ne (ha.2.2 (Ioo_subset_Icc_self hbi))
      intro he
      have heq : b=a := hun b ⟨hbi,ha.2.1.trans_eq he.symm,
        fun z hz => (ha.2.2 hz).trans_eq he.symm⟩
      exact hb.2 (by rw [heq]; exact mem_ball_self hε)
    filter_upwards [hnear,ht.eventually_const_lt hlt] with i hi h
    exact mem_ball.mp (by
      by_contra hm
      exact (not_le.mpr h) (hmax (show c i ∈ D from ⟨hi,hm⟩)))
  filter_upwards [hnear] with i hi
  exact mem_ball.mp (by by_contra hm;exact hd ⟨c i,hi,hm⟩)

theorem peak_iff (hs : 0<1+2*s) (hu : LB.QData s U W) (ha : Peak U W a)
    (hun : ∀ b, Peak U W b → b=a) {c : ℕ → ℝ}
    (hc : ∀ᶠ i in atTop, c i∈Ioo (-1:ℝ) 1) :
    Tendsto (fun i => FG.objective U W (c i)) atTop (𝓝 (FG.objective U W a)) ↔
      Tendsto c atTop (𝓝 a) :=
  ⟨peak_tends hs hu ha hun hc,fun ht =>
    ((objective_cont hs hu).continuousAt (isOpen_Ioo.mem_nhds ha.1)).tendsto.comp ht⟩

end Planar.LX
