import JSProbeBound
import JSAdj

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem strict_growth (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (A : ℝ) :
    ∃ η>0, ∀ c d, 0<c → c<d → d<η →
      V.dist n s c+A*(V.gap n s d-V.gap n s c)<V.dist n s d := by
  have hm : ContDiffAt ℝ 1 (J0 n s) 0 := smooth_moment hs (show 0≤2 by decide)
  have hJ := hm.hasStrictDerivAt le_rfl
  have hl := s_limit hJ
  have hg := s_limit (strict_at_origin hn hs).2
  have h₀ : Tendsto (fun p : ℝ×ℝ => (J0 n s p.2-J0 n s 0)/p.2)
      pairs (𝓝 (deriv (J0 n s) 0)) := by
    simpa only [Function.comp_def,zero_add,smul_eq_mul,← div_eq_inv_mul] using
      hJ.hasDerivAt.tendsto_slope_zero_right.comp pair_last
  have hv := (V.flat_limit hn hs).2.2
  have hx : Tendsto (fun p : ℝ×ℝ => V.dist n s p.1) pairs (𝓝 0) := by
    have ht := (hv.comp pair_first).mul (pair_first.mono_right nhdsWithin_le_nhds)
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [pair_data] with p hp
    exact div_mul_cancel₀ _ hp.1.ne'
  have hj := hm.continuousAt.tendsto.comp (pair_last.mono_right nhdsWithin_le_nhds)
  have H := (((hj.mul_const A).mul hg).add (hl.mul hx)).add (hl.sub h₀).abs
  simp only [mul_zero,zero_add,sub_self,abs_zero] at H
  have hp : 0<J0 n s 0 := mass_pos (high_arc s le_rfl) hs
  have hw := H.eventually_lt (hj.mul (hv.comp pair_last)) (mul_pos hp (V.peak_pos hn hs))
  apply pair_small
  filter_upwards [pair_data,hw] with p hd he
  obtain ⟨t,ht,hh⟩ := distance_convex hs hd.1 hd.2
  exact climb hd.1 hd.2 (mass_pos (high_arc s (hd.1.trans hd.2).le) hs) ht hh he

end Planar.JS
