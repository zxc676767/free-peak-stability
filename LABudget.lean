import LAWeight

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LA
open Dimension ND BP Ref CX JS JGTV
variable {s u v a b x y t l r c d e : ℝ} {z : Space 2} {f : Space 2 → ℝ}

theorem budget (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Law s f) (hk : 0<slopeF s u v f) (hc : 0≤offsetF s u v f)
    (ha : 0<a) (hu : a≤u) (hv : v≤b)
    (hE : ∀ x y, Star u v a b x y →
      e*(w s (offsetF s u v f) x-w s (offsetF s u v f) y)^2 ≤
        defect (H s u v f z x) (H s u v f z y)) :
    gain s u v f * e * (∫ x in Icc a b, kernel s u v x) ≤ mismatch s u v f := by
  have h₀ : JS.Cross s u v (profile s f) (secant s u v f) := secant_cross (profile_arc hf (by decide)) h.lo h.hi hk
  have hi := delta_int (n:=2) hs h₀.first h₀.second u v
  have hsub : Icc a b ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1
  refine le_trans ?_ (setIntegral_mono_set hi (Eventually.of_forall
    (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) (Eventually.of_forall hsub))
  rw [← integral_const_mul]
  apply setIntegral_mono_on (((kernel_integral hs h).1.mono_set hsub).const_mul _)
    (hi.mono_set hsub) measurableSet_Icc
  intro x hx
  have hx' : 0<x := hsub hx
  rw [h₀.sign _ hx',← sub_nonpos,← test_identity hf hk hc h hx' z e]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sign_test hf hk hc h hu hv hE hx' hx)

theorem cap (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) (hd : 0<d) :
    ∀ᶠ f in near 2 s, mismatch s u v f ≤ (1+d)*V.errorV s f := by
  filter_upwards [near_data 2 s,near_cross (by decide) hs h,
    (JS.budget (by decide) hs h).bound hd] with f hf hk he
  rw [Real.norm_of_nonneg hf.2.le,Real.norm_eq_abs] at he
  have hp := mul_nonneg (V.coeff_pos (by decide) hs).le (pow_nonneg hk.2.1 (2+1))
  linarith only [(le_abs_self _).trans he,hp]

end Planar.LA
