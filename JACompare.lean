import JAWeak

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


open JH QC
theorem probe_gap (a b c t y : ℝ) :
    |probe a b y - probe c t y| ≤ (|a-c|+|b-t| * |y|)/TG.K := by
  apply (QE.phi_abs _ _).trans
  apply div_le_div_of_nonneg_right _ TG.K_pos.le
  rw [show a-b*y-(c-t*y)=a-c-(b-t)*y by ring,←abs_mul]
  exact abs_sub _ _

theorem average_gap (hn : 0 < n) (a b c t : ℝ) :
    |average n a b - average n c t| ≤
      (|a-c|+|b-t| * (d n/Real.sqrt n))/TG.K := by
  letI := cond_all n
  have hi := (U_int hn).abs.const_mul |b-t|
  have h₁ : Integrable (fun z => (|a-c|+|b-t| * |U n z|)/TG.K) (cond n) :=
    ((integrable_const _).add hi).div_const _
  unfold average
  rw [←integral_sub (probe_int n a b) (probe_int n c t)]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    ((probe_int n a b).sub (probe_int n c t)).abs h₁
      (fun z => probe_gap a b c t (U n z))).trans_eq ?_)
  rw [integral_div,integral_add (integrable_const _) hi,integral_const_mul,U_abs hn]
  simp

theorem varying {N : ℕ → ℕ} {A B : ℕ → ℝ} {p q : ℝ}
    (hn : Tendsto N atTop atTop) (ha : Tendsto A atTop (𝓝 p)) (hb : Tendsto B atTop (𝓝 q)) :
    Tendsto (fun j => average (N j) (A j) (B j)) atTop (𝓝 (∫ x, probe p q x ∂half)) := by
  have hh := (((ha.sub_const p).abs).add (((hb.sub_const q).abs).mul
    (d_limit.comp hn))).div_const TG.K
  simp only [sub_self,abs_zero,zero_mul,add_zero,zero_div] at hh
  have hc := (average_limit p q).comp hn
  have hl := hc.sub hh
  have hu := hc.add hh
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    have h := (abs_le.mp (average_gap hj (A j) (B j) p q)).1
    simp only [Function.comp_apply,Pi.sub_apply]
    linarith only [h]
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    exact sub_le_iff_le_add'.mp (abs_le.mp (average_gap hj (A j) (B j) p q)).2

end Planar.JA
