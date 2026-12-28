import JSStrict
import JSRelative

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


/-- The secant curvature is asymptotically equivalent to the exact vertical
distance to the optimal boundary at the actual mean. Both quantities may
vanish together: the statement uses a relative error, including at zeros. -/
theorem excess_equiv (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    excess s ~[near n s] mismatch s u v := by
  obtain ⟨he,hg⟩ := strict_comparison hn hs h
  have hl := loss_mismatch hn hs h
  have h₁ := hg.trans_isBigO (he.isBigO_symm.trans hl)
  have ht := (gloss_limit hn hs h).add (deficit_limit hn hs)
  rw [zero_add] at ht
  have h₂ := small_product ht hl
  have hv := (smooth_pair hs).2.continuousAt.tendsto.comp (offset_limit hn hs h)
  have hw := hv.sub ((gloss_limit hn hs h).pow 2)
  rw [V.gap_zero hs,zero_pow (by decide : 2≠0),sub_zero] at hw
  have h₃ := small_product hw (mass_mismatch hn hs h).1
  refine IsLittleO.isEquivalent (((h₁.sub h₂).add h₃).congr' ?_ EventuallyEq.rfl)
  filter_upwards [near_cross hn hs h,near_data n s] with f hc hf
  simp only [Pi.sub_apply,excess,Function.comp_apply]
  rw [(secant_identity hn hs h hf.1 hc.1).1]
  unfold ggap
  ring

theorem residual_excess (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    residual s u v =O[near n s] excess s ∧
    (fun f => mass s u v f-1) =O[near n s] excess s ∧
    (fun f => offsetF s u v f-matched s f) =O[near n s] excess s := by
  have he := (excess_equiv hn hs h).isBigO_symm
  refine ⟨IsBigO.trans ?_ he,(mass_mismatch hn hs h).1.trans he,
    (strict_comparison hn hs h).1.isBigO_symm.trans ((loss_mismatch hn hs h).trans he)⟩
  obtain ⟨A,_,hA⟩ := weighted hn hs h.lo h.hi
  refine isBigO_iff.mpr ⟨A,?_⟩
  filter_upwards [near_cross hn hs h] with f hc
  rw [Real.norm_of_nonneg (show 0≤mismatch s u v f from delta_nn _ _ _ _ _),
    Real.norm_of_nonneg (show 0≤residual s u v f from integral_nonneg (fun x =>
      mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one (sq_nonneg x))))]
  exact hA hc.2.2

end Planar.JS
