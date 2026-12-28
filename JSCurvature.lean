import JSUpper

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


open scoped Pointwise
open JGTV
variable {A B : Set (Space n)}


/-- The Brunn–Minkowski deficit only charges the curvature part of the
secant error. This estimate is independent of quantitative stability. -/
theorem curvature_bm (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    ∃ C > 0, ∀ᶠ f in near n s, ∀ z, ∀ r ∈ Icc (0:ℝ) 1,
      volume.real (mix (H s u v f z u) (H s u v f z v) r)-1 ≤ C*mismatch s u v f := by
  obtain ⟨C,hC,hC'⟩ := compact hn hs h.lo le_rfl h.hi le_rfl
  obtain ⟨L,hL,hL'⟩ := near_floor hn hs h h.lo
  refine ⟨C/L^n,by positivity,?_⟩
  filter_upwards [near_data n s,near_cross hn hs h,hL'] with f hf hc hl
  intro z r hr
  obtain ⟨y,hy,hi⟩ := mix_sub hf.1 h.lo h.hi hc.2.1 z hr
  have ht := h.lo.trans_le hy.1
  have hsol : PR.Solid (H s u v f z y) :=
    HG.body_solid hf.1 (scale_pos hf.1 hc.1) hc.2.1 z (MT.T_mem _ ht)
  refine (sub_le_sub_right (measureReal_mono hi hsol.compact.measure_lt_top.ne) _).trans ?_
  have hw := hC' hc.2.2 y hy
  have ht' := hl y hy.1
  have hp := pow_pos (hL.trans_le ht') n
  have he := H_volume hf.1 hn hc.1 hc.2.1 z ht
  rw [← he,abs_sub_comm,← mul_sub_one,abs_mul,abs_of_pos hp] at hw
  rw [div_mul_eq_mul_div]
  exact ((le_abs_self _).trans ((le_div_iff₀' hp).mpr hw)).trans
    (div_le_div_of_nonneg_left (mul_nonneg hC.le (delta_nn _ _ _ _ _)) (pow_pos hL _)
      (pow_le_pow_left₀ hL.le ht' _))

theorem curvature_upper (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hq : QuantitativeBM n) :
    ∃ C > 0, ∀ᶠ f in near n s,
      FP.dist s f ≤ C*(V.errorV s f+Real.sqrt (mismatch s u v f)) := by
  obtain ⟨D,hD,hD'⟩ := hq
  obtain ⟨C,hC,hC'⟩ := curvature_bm hn hs h
  obtain ⟨A,hA,hA'⟩ := JGTV.near_upper hn hs h
  refine ⟨A*(1+D*Real.sqrt C),by positivity,?_⟩
  filter_upwards [near_data n s,near_cross hn hs h,hC',hA'] with f hf hc hm ha
  have ht (x : ℝ) (hx : 0<x) : PR.Solid (H s u v f 0 x) :=
    HG.body_solid hf.1 (scale_pos hf.1 hc.1) hc.2.1 0 (MT.T_mem _ hx)
  obtain ⟨hu,hv⟩ := H_unit hf.1 hn h.lo h.hi hc.1 0
  obtain ⟨w,hw⟩ := hD' _ _ (ht _ h.lo) (ht _ (h.lo.trans h.hi)) hu hv
  obtain ⟨z,hz⟩ := relative_translation hf.1 h.lo h.hi hc.1 hc.2.1 w
  have hd := hw.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hm 0 (1/2) ⟨by norm_num,by norm_num⟩)) hD.le)
  rw [← hz,Real.sqrt_mul hC.le] at hd
  refine (ha z).trans ?_
  rw [mul_assoc A]
  apply mul_le_mul_of_nonneg_left _ hA.le
  linarith only [hd,Real.sqrt_nonneg (mismatch s u v f),
    mul_nonneg (mul_nonneg hD.le (Real.sqrt_nonneg C)) hf.2.le]

end Planar.JS
