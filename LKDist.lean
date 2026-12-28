import LKLevels

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LK
open Dimension ND BP Ref

open JS JGTV
variable {n : ℕ} {s u v a b t C D ε : ℝ} {f : Space n → ℝ}
  {Q : Set (Space n) → Set (Space n) → Prop}
theorem BMOn.near_discrepancy (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (h : Roots n s u v) (hq : BMOn n Q D) (hD : 0<D) :
    ∃ C > 0, ∀ᶠ f in near n s, AtRoots s Q f → ∃ z, discrepancy s u v f z ≤ C*Real.sqrt (V.errorV s f) := by
  obtain ⟨C,hC,hC'⟩ := near_bm hn hs h
  refine ⟨D*Real.sqrt C,by positivity,?_⟩
  filter_upwards [near_data n s,near_cross hn hs h,hC'] with f hf hc hm
  intro hQ
  have ht (x : ℝ) (hx : 0<x) : PR.Solid (H s u v f 0 x) :=
    HG.body_solid hf.1 (scale_pos hf.1 hc.1) hc.2.1 0 (MT.T_mem _ hx)
  obtain ⟨hu,hv⟩ := H_unit hf.1 hn h.lo h.hi hc.1 0
  obtain ⟨w,hw⟩ := hq _ _ (ht _ h.lo) (ht _ (h.lo.trans h.hi))
    (hQ.secant h hn hf.1 hc.1 hc.2.1) hu hv
  obtain ⟨z,hz⟩ := relative_translation hf.1 h.lo h.hi hc.1 hc.2.1 w
  refine ⟨z,?_⟩
  rw [hz,mul_assoc,← Real.sqrt_mul hC.le]
  refine hw.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hD.le)
  linarith only [(hm 0 (1/2) ⟨by norm_num,by norm_num⟩).2]

theorem BMOn.near_dist (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hq : BMOn n Q D) (hD : 0<D) :
    ∃ C > 0, ∀ᶠ f in near n s, AtRoots s Q f → FP.dist s f ≤ C*Real.sqrt (V.errorV s f) := by
  obtain ⟨u,v,h⟩ := roots_exist hn hs
  obtain ⟨B,hB,hB'⟩ := hq.near_discrepancy hn hs h hD
  obtain ⟨A,hA,hA'⟩ := JGTV.near_upper hn hs h
  refine ⟨A*(1+B),by positivity,?_⟩
  filter_upwards [near_data n s,hA',hB',
    (error_limit n s).eventually (eventually_lt_nhds zero_lt_one)] with f hf ha hd he
  intro hQ
  obtain ⟨z,hz⟩ := hd hQ
  have hl : V.errorV s f ≤ Real.sqrt (V.errorV s f) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hf.2,he])
  exact (ha z).trans ((mul_le_mul_of_nonneg_left (add_le_add hl hz) hA.le).trans_eq (by ring))

/-- The free-peak square-root upper estimate holds for all densities satisfying
the geometric condition at the two normalized levels. -/
theorem BMOn.global_dist (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hq : BMOn n Q D) (hD : 0<D) :
    ∃ C > 0, ∀ f : Space n → ℝ, Law s f → AtRoots s Q f → FP.dist s f ≤ C*Real.sqrt (V.errorV s f) := by
  obtain ⟨A,hA,hA'⟩ := hq.near_dist hn hs hD
  obtain ⟨ε,hε,he⟩ := near_iff.mp hA'
  have hp := Real.sqrt_pos.mpr hε
  refine ⟨max A (1/Real.sqrt ε),hA.trans_le (le_max_left _ _),?_⟩
  intro f hf hQ
  have hv : 0≤V.errorV s f := sub_nonneg.mpr (hf.var_sharp hn hs).1
  rcases hv.eq_or_lt with h|h
  · exact (FP.bounds hf hn hs).2.trans
      (((V.zero_dist hf hn hs).mpr h.symm).le.trans (by rw [← h]; simp))
  rcases lt_or_ge (V.errorV s f) ε with h'|h'
  · exact (he f hf ⟨h,h'⟩ hQ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  refine (JGTV.dist_le_one hf hn hs).trans ?_
  exact le_trans (b:=1/Real.sqrt ε*Real.sqrt ε) (by rw [div_mul_cancel₀ _ hp.ne'])
    (mul_le_mul (le_max_right _ _) (Real.sqrt_le_sqrt h') hp.le
      (hA.le.trans (le_max_left _ _)))


/-- Only the input class is restricted. The infimum remains over all the
free-peak comparison gauges in the original Euclidean space. -/
def modulusOn (n : ℕ) (s : ℝ) (Q : Set (Space n) → Set (Space n) → Prop) (ε : ℝ) :=
  sSup {r | ∃ f : Space n → ℝ, Law s f ∧ AtRoots s Q f ∧ V.errorV s f ≤ ε ∧ FP.dist s f=r}

theorem BMOn.global_modulus (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hq : BMOn n Q D) (hD : 0<D) :
    ∃ C > 0, ∀ ε ≥ 0, modulusOn n s Q ε ≤ C*Real.sqrt ε := by
  obtain ⟨C,hC,hC'⟩ := hq.global_dist hn hs hD
  refine ⟨C,hC,?_⟩
  intro ε _
  unfold modulusOn
  apply Real.sSup_le
  · rintro _ ⟨f,hf,hq',hv,rfl⟩
    exact (hC' f hf hq').trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) hC.le)
  exact mul_nonneg hC.le (Real.sqrt_nonneg _)

end Planar.LK
