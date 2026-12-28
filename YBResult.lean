import YBOpt

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YB
open YH YJ
variable {n : ℕ} {s c d z t β : ℝ}

/-- In the endpoint regime the optimal intercept is exactly -1. -/
theorem endpoint (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (ht : 1<t)
    (hz : z∈Ioo (-1:ℝ) 0) (he : a n s z=q n s)
    (h : price n s z≤t*price n s (-z)) :
    Opt n s t z (-1) := by
  have hc : z∈Ico z 0 := ⟨le_rfl,hz.2⟩
  have ho := optimum hn hs ht hz he hc (sub_nonpos.mpr h) (.inl rfl)
  rwa [(intercept_range hs ht hz he hc).2.mpr rfl] at ho

/-- In the interior regime the unique crossing of the two prices yields
a unique intercept strictly between -1 and zero. -/
theorem interior (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (ht : 1<t)
    (hz : z∈Ioo (-1:ℝ) 0) (he : a n s z=q n s)
    (h : t*price n s (-z) < price n s z) :
    ∃ c∈Ioo z 0, price n s c=t*price n s (-c) ∧
      (∀ d∈Icc z 0, price n s d=t*price n s (-d) → d=c) ∧
      intercept n s t c∈Ioo (-1:ℝ) 0 ∧ Opt n s t c (intercept n s t c) := by
  obtain ⟨c,hc,hx,hu⟩ := crossing hn hs ht hz he h
  have hc' : c∈Ico z 0 := ⟨hc.1.le,hc.2⟩
  have hh : cross n s t c=0 := sub_eq_zero.mpr hx
  obtain ⟨hb,hb'⟩ := intercept_range hs ht hz he hc'
  exact ⟨c,hc,hx,hu,⟨hb.1.lt_of_ne (fun h' => hc.1.ne' (hb'.mp h'.symm)),hb.2⟩,
    optimum hn hs ht hz he hc' hh.le (.inr hh)⟩

/-- Complete normalized binary minimax formula. The two cases include
the transition value itself in the endpoint regime. -/
theorem binary (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (ht : 1<t) :
    ∃ z∈Ioo (-1:ℝ) 0, a n s z=q n s ∧
      ∃ c∈Ico z 0, Opt n s t c (intercept n s t c) ∧
        (price n s z≤t*price n s (-z) → c=z ∧ intercept n s t c= -1) ∧
        (t*price n s (-z) < price n s z → z<c ∧ -1 < intercept n s t c ∧
          price n s c=t*price n s (-c) ∧
          ∀ d∈Icc z 0, price n s d=t*price n s (-d) → d=c) := by
  obtain ⟨z,hz,he⟩ := a_mean hn hs
  refine ⟨z,hz,he,?_⟩
  rcases le_or_gt (price n s z) (t*price n s (-z)) with h|h
  · have hc : z∈Ico z 0 := ⟨le_rfl,hz.2⟩
    exact ⟨z,hc,optimum hn hs ht hz he hc (sub_nonpos.mpr h) (.inl rfl),
      fun _ => ⟨rfl,(intercept_range hs ht hz he hc).2.mpr rfl⟩,fun h' => (not_lt.mpr h h').elim⟩
  obtain ⟨c,hc,hx,hu,hb,ho⟩ := interior hn hs ht hz he h
  exact ⟨c,⟨hc.1.le,hc.2⟩,ho,fun h' => (not_le.mpr h h').elim,fun _ => ⟨hc.1,hb.1,hx,hu⟩⟩

end Planar.YB
