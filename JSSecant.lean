import JSNear
import JSFlat

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem near_cross (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    ∀ᶠ f in near n s, 0<slopeF s u v f ∧ 0≤offsetF s u v f ∧
      Cross s u v (profile s f) (secant s u v f) := by
  filter_upwards [near_data n s, (slope_limit hn hs h).eventually
    (eventually_gt_nhds (target_pos hs))] with f hf hk
  exact ⟨hk,offset_nn (profile_arc hf.1 hn) h.lo h.hi hk,
    secant_cross (profile_arc hf.1 hn) h.lo h.hi hk⟩

def mismatch (s u v : ℝ) (f : Space n → ℝ) := delta n u v (profile s f) (secant s u v f)
def mass (s u v : ℝ) (f : Space n → ℝ) := moment n (secant s u v f) 0
def residual (s u v : ℝ) (f : Space n → ℝ) := weight n (profile s f) (secant s u v f)

theorem near_bound (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    ∃ A > 0, ∀ᶠ f in near n s, mismatch s u v f ≤ 2*V.errorV s f ∧
      residual s u v f ≤ A*V.errorV s f ∧ |mass s u v f-1| ≤ A*V.errorV s f ∧
      offsetF s u v f^(n+1) ≤ (4/V.coeff n s)*V.errorV s f := by
  obtain ⟨A,hA,hW⟩ := weighted hn hs h.lo h.hi
  obtain ⟨b,hb,hb'⟩ := coefficient hn hs h hA hW
  refine ⟨A*2,by positivity,?_⟩
  have ha : 0<1/2/(A*2) := by positivity
  filter_upwards [near_data n s, near_cross hn hs h,
    (offset_limit hn hs h).eventually (eventually_lt_nhds hb),
    (error_limit n s).eventually (eventually_lt_nhds ha)] with f hf hc ht he
  obtain ⟨hk,hc,H⟩ := hc
  have hm := profile_mass hf.1 hn
  have ht' : offsetF s u v f < b := ht
  have hi := hb' H hm (k:=slopeF s u v f) (c:=offsetF s u v f) rfl hk ⟨hc,ht'.le⟩
  rw [← (profile_mom hf.1 hn hs).2,← V.errorV] at hi
  have hz := mass_pos H.second hs
  have hp := V.coeff_pos hn hs
  have hnn := delta_nn n u v (profile s f) (secant s u v f)
  have h₁ := mul_nonneg hz.le (mul_nonneg (half_pos hp).le (pow_nonneg hc (n+1)))
  have hd : mismatch s u v f ≤ 2*V.errorV s f := by
    unfold mismatch
    linarith only [hi,h₁]
  have hw : residual s u v f ≤ A*2*V.errorV s f :=
    (hW H).trans ((mul_le_mul_of_nonneg_left hd hA.le).trans_eq (mul_assoc _ _ _).symm)
  have hm' := moment_small hs H.first H.second (by norm_num : 0≤1)
  rw [hm] at hm'
  have hz' := hm'.trans hw
  refine ⟨hd,hw,hz',?_⟩
  have he' := (lt_div_iff₀ (by positivity : 0<A*2)).mp he
  have hv : 1/2 ≤ moment n (secant s u v f) 0 := by
    linarith only [he',(abs_le.mp hz').1]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  have h₂ := mul_le_mul_of_nonneg_right hv
    (mul_nonneg (half_pos hp).le (pow_nonneg hc (n+1)))
  linarith only [hi,h₂,hnn]

theorem mass_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    Tendsto (mass s u v) (near n s) (𝓝 1) := by
  obtain ⟨A,_,hA⟩ := near_bound hn hs h
  have ht := (error_limit n s).const_mul A
  rw [mul_zero] at ht
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [hA,ht.eventually (eventually_lt_nhds hε)] with f hf hh
  rw [Real.dist_eq]
  exact hf.2.2.1.trans_lt hh

end Planar.JS
