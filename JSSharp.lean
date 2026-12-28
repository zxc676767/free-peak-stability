import JSSecant

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


def gloss (s u v : ℝ) (f : Space n → ℝ) := V.loss n s (offsetF s u v f)
def ggap (s u v : ℝ) (f : Space n → ℝ) := V.gap n s (offsetF s u v f)

theorem secant_identity (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Law s f) (hk : 0<slopeF s u v f) :
    mismatch s u v f=V.errorV s f-(TS.deficit n s f)^2+
      mass s u v f*((gloss s u v f)^2-ggap s u v f) ∧
    |mass s u v f*gloss s u v f-TS.deficit n s f| ≤
      (Center.mu n s+2)*residual s u v f := by
  have H : Cross s u v (profile s f) (secant s u v f) :=
    secant_cross (profile_arc hf hn) h.lo h.hi hk
  have he : avg n (secant s u v f) = avg n (BP.high s (offsetF s u v f)) :=
    avg_scale _ _ hk
  have hv : BP.var n (secant s u v f) = BP.var n (BP.high s (offsetF s u v f)) :=
    var_scale _ _ hk
  have h₀ := profile_mass hf hn
  have hi := identity hs h H h₀
  have hd := loss_diff hs H.first H.second h₀
  obtain ⟨hm,hv'⟩ := profile_mom hf hn hs
  rw [← hm,← hv',he,hv] at hi
  rw [← hm,he] at hd
  exact ⟨hi,hd⟩

theorem gloss_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    Tendsto (gloss s u v) (near n s) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨b,hb,hb'⟩ := flat_small hn hs (half_pos hε)
  filter_upwards [near_cross hn hs h,(offset_limit hn hs h).eventually
    (eventually_lt_nhds hb)] with f hf hc
  obtain ⟨h₁,h₂,_⟩ := hb' _ ⟨hf.2.1,hc.le⟩
  rw [Real.dist_eq,sub_zero,gloss,abs_of_nonneg h₁]
  exact h₂.trans_lt (half_lt_self hε)

theorem sharp (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    (fun f => mismatch s u v f+mass s u v f*ggap s u v f-V.errorV s f)
      =o[near n s] (V.errorV s) := by
  obtain ⟨A,hA,hA'⟩ := near_bound hn hs h
  have hm := (V.coeff_aux hs).1
  have hd := deficit_limit hn hs
  have hg := gloss_limit hn hs h
  have hl := ((hg.add hd).abs.mul_const ((Center.mu n s+2)*A)).add
    ((hg.mul hd).abs.mul_const A)
  simp only [zero_add,zero_mul,abs_zero] at hl
  refine isLittleO_iff.mpr ?_
  intro ε hε
  filter_upwards [near_data n s,near_cross hn hs h,hA',
    hl.eventually (eventually_lt_nhds hε)] with f hf hc ha ht
  have hL : |gloss s u v f + TS.deficit n s f| * ((Center.mu n s+2)*A) +
       |gloss s u v f*TS.deficit n s f| * A < ε := ht
  obtain ⟨he,hD⟩ := secant_identity hn hs h hf.1 hc.1
  have hw := hD.trans (mul_le_mul_of_nonneg_left ha.2.1 (by positivity))
  have hz := ha.2.2.1
  rw [Real.norm_eq_abs,Real.norm_of_nonneg hf.2.le,he]
  rw [show V.errorV s f-(TS.deficit n s f)^2+
       mass s u v f*((gloss s u v f)^2-ggap s u v f)+mass s u v f*ggap s u v f-V.errorV s f =
        (gloss s u v f + TS.deficit n s f)*(mass s u v f*gloss s u v f-TS.deficit n s f)-
        (gloss s u v f*TS.deficit n s f)*(mass s u v f-1) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul (gloss s u v f*TS.deficit n s f)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hz (abs_nonneg _))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hL.le hf.2.le)
  exact le_of_eq (by ring)

end Planar.JS
