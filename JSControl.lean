import JSNormalize

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem strict_bigO {α : Type*} {l : Filter α} {A B : α → ℝ} (h : ContDiffAt ℝ 1 F 0)
    (ha : Tendsto A l (𝓝 0)) (hb : Tendsto B l (𝓝 0)) :
    (fun x => F (A x)-F (B x)) =O[l] (fun x => A x-B x) := by
  have hl := ((HasStrictFDerivAt.isLittleO (h.hasStrictDerivAt le_rfl)).comp_tendsto
    (ha.prodMk_nhds hb)).isBigO
  simp only [Function.comp_def,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,
    smul_eq_mul] at hl
  apply (hl.add (isBigO_const_mul_self (deriv F 0) _ _)).congr_left
  intro x
  ring

theorem smooth_sum (hs : 0<1+(n:ℝ)*s) :
    ContDiffAt ℝ 1 (fun c => sumMom n (BP.high s c)) 0 :=
  (smooth_moment hs (by decide : 0≤2)).add (smooth_moment hs le_rfl)

theorem bounded_mul {α : Type*} {l : Filter α} {A B C : α → ℝ} (ha : Tendsto A l (𝓝 x))
    (hb : B =O[l] C) : (fun t => A t*B t) =O[l] C :=
  ((isBigO_const_of_tendsto ha (one_ne_zero : (1:ℝ)≠0)).mul hb).congr_right (fun _ => one_mul _)

theorem big_of_abs {α : Type*} {l : Filter α} {A B C : α → ℝ} (hb : B =O[l] C)
    (h : ∀ᶠ x in l, A x = |B x|) : A =O[l] C := by
  refine IsBigO.trans (IsBigO.of_bound' ?_) hb
  filter_upwards [h] with x hx
  rw [hx,Real.norm_eq_abs,Real.norm_eq_abs,abs_abs]

theorem big_of_le {α : Type*} {l : Filter α} {A B C : α → ℝ} (hb : B =O[l] C)
    (h : ∀ᶠ x in l, 0≤A x ∧ A x≤B x) : A =O[l] C := by
  refine IsBigO.trans (IsBigO.of_bound' ?_) hb
  filter_upwards [h] with x hx
  rw [Real.norm_of_nonneg hx.1,Real.norm_eq_abs]
  exact hx.2.trans (le_abs_self _)

end Planar.JS
