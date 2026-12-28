import JSMid
import JSShift
import JGTVNear

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


open scoped Pointwise
open JGTV
variable {A B : Set (Space n)}


/-- Equal-volume quantitative Brunn–Minkowski at the midpoint.
This is the external convex-geometric input. -/
def QuantitativeBM (n : ℕ) : Prop :=
  ∃ C > 0, ∀ A B : Set (Space n), PR.Solid A → PR.Solid B →
    volume.real A=1 → volume.real B=1 →
      ∃ w, HG.delta (BL.shell A w 1) B ≤ C*Real.sqrt (volume.real (mix A B (1/2))-1)

theorem near_discrepancy (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (h : Roots n s u v) (hq : QuantitativeBM n) :
    ∃ C > 0, ∀ᶠ f in near n s, ∃ z, discrepancy s u v f z ≤ C*Real.sqrt (V.errorV s f) := by
  obtain ⟨D,hD,hD'⟩ := hq
  obtain ⟨C,hC,hC'⟩ := near_bm hn hs h
  refine ⟨D*Real.sqrt C,by positivity,?_⟩
  filter_upwards [near_data n s,near_cross hn hs h,hC'] with f hf hc hm
  have ht (x : ℝ) (hx : 0<x) : PR.Solid (H s u v f 0 x) :=
    HG.body_solid hf.1 (scale_pos hf.1 hc.1) hc.2.1 0 (MT.T_mem _ hx)
  obtain ⟨hu,hv⟩ := H_unit hf.1 hn h.lo h.hi hc.1 0
  obtain ⟨w,hw⟩ := hD' _ _ (ht _ h.lo) (ht _ (h.lo.trans h.hi)) hu hv
  obtain ⟨z,hz⟩ := relative_translation hf.1 h.lo h.hi hc.1 hc.2.1 w
  refine ⟨z,?_⟩
  rw [hz,mul_assoc,← Real.sqrt_mul hC.le]
  refine hw.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hD.le)
  linarith only [(hm 0 (1/2) ⟨by norm_num,by norm_num⟩).2]

theorem near_dist (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hq : QuantitativeBM n) :
    ∃ C > 0, ∀ᶠ f in near n s, FP.dist s f ≤ C*Real.sqrt (V.errorV s f) := by
  obtain ⟨u,v,h⟩ := roots_exist hn hs
  obtain ⟨D,hD,hD'⟩ := near_discrepancy hn hs h hq
  obtain ⟨A,hA,hA'⟩ := JGTV.near_upper hn hs h
  refine ⟨A*(1+D),by positivity,?_⟩
  filter_upwards [near_data n s,hA',hD',
    (error_limit n s).eventually (eventually_lt_nhds zero_lt_one)] with f hf ha hd he
  obtain ⟨z,hz⟩ := hd
  have hl : V.errorV s f ≤ Real.sqrt (V.errorV s f) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hf.2,he])
  exact (ha z).trans ((mul_le_mul_of_nonneg_left (add_le_add hl hz) hA.le).trans_eq (by ring))

/-- The free-peak square-root upper estimate holds globally, conditional
on the equal-volume quantitative Brunn–Minkowski theorem. -/
theorem global_dist (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hq : QuantitativeBM n) :
    ∃ C > 0, ∀ f : Space n → ℝ, Law s f → FP.dist s f ≤ C*Real.sqrt (V.errorV s f) := by
  obtain ⟨A,hA,hA'⟩ := near_dist hn hs hq
  obtain ⟨ε,hε,he⟩ := near_iff.mp hA'
  have hp := Real.sqrt_pos.mpr hε
  refine ⟨max A (1/Real.sqrt ε),hA.trans_le (le_max_left _ _),?_⟩
  intro f hf
  have hv : 0≤V.errorV s f := sub_nonneg.mpr (hf.var_sharp hn hs).1
  rcases hv.eq_or_lt with h|h
  · exact (FP.bounds hf hn hs).2.trans
      (((V.zero_dist hf hn hs).mpr h.symm).le.trans (by rw [← h]; simp))
  rcases lt_or_ge (V.errorV s f) ε with h'|h'
  · exact (he f hf ⟨h,h'⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  refine (JGTV.dist_le_one hf hn hs).trans ?_
  exact le_trans (b:=1/Real.sqrt ε*Real.sqrt ε) (by rw [div_mul_cancel₀ _ hp.ne'])
    (mul_le_mul (le_max_right _ _) (Real.sqrt_le_sqrt h') hp.le
      (hA.le.trans (le_max_left _ _)))

theorem global_modulus (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hq : QuantitativeBM n) :
    ∃ C > 0, ∀ ε ≥ 0, FP.modulus n s ε ≤ C*Real.sqrt ε := by
  obtain ⟨C,hC,hC'⟩ := global_dist hn hs hq
  refine ⟨C,hC,?_⟩
  intro ε hε
  obtain ⟨g,hg,_,he,_⟩ := (BL.endpoints hn hs one_pos).2
  have hg' : V.errorV s g=0 := sub_eq_zero.mpr ((hg.var_sharp hn hs).2.mpr he).symm
  refine csSup_le ⟨_,g,hg,hg'.le.trans hε,rfl⟩ ?_
  rintro _ ⟨f,hf,hv,rfl⟩
  exact (hC' f hf).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) hC.le)

end Planar.JS
