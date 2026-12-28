import JSFitted

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


def weightedCost (n : ℕ) (s c : ℝ) (f : Space n → ℝ) :=
  ∫ x in Ioi (0:ℝ), |V.lift f x - V.flat n s c x| * (1+x^2)

theorem model_diff (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (hc : 0≤matched s f) (hx : 0<x) :
    diff n (profile s f) (fitted s f) x = V.flat n s (matched s f) x - V.lift f x := by
  rw [diff,V.lift,CX.p,profile_tilt hf hn x hx,fitted,model,mul_pow,scaleN_pow hn hs hc,
    V.flat,mul_sub]
  ring

theorem cost_eq (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f) (hc : 0≤matched s f) :
    weightedCost n s (matched s f) f = weight n (profile s f) (fitted s f) := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [model_diff hn hs hf hc hx,abs_sub_comm]

theorem tv_le_cost (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f) (hc : 0≤matched s f) :
    2*V.tv (V.lift f) (V.flat n s (matched s f)) ≤ weightedCost n s (matched s f) f := by
  have ha : Arc s (fitted s f) := (high_arc s hc).mul (scaleN_pos hs hc)
  rw [V.tv,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),cost_eq hn hs hf hc]
  have he : (∫ x in Ioi (0:ℝ),|V.lift f x-V.flat n s (matched s f) x|) =
      ∫ x in Ioi (0:ℝ), |diff n (profile s f) (fitted s f) x| := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [model_diff hn hs hf hc hx,abs_sub_comm]
  rw [he]
  refine integral_mono (diff_zero hs (profile_arc hf hn) ha).1.abs
    (weight_int hs (profile_arc hf hn) ha) ?_
  intro x
  exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

theorem excess_le_cost (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f) (hc : 0≤matched s f)
    (hm : BL.mean f = avg n (BP.high s (matched s f))) :
    excess s f ≤ weightedCost n s (matched s f) f := by
  have hp := scaleN_pos hs hc
  have ha : Arc s (fitted s f) := (high_arc s hc).mul hp
  have h₀ : moment n (fitted s f) 0=1 := by
    unfold fitted model
    rw [moment_scale,scaleN_pow hn hs hc,
      inv_mul_cancel₀ (mass_pos (high_arc s hc) hs).ne']
  obtain ⟨hm',hv⟩ := profile_mom hf hn hs
  have he : excess s f=moment n (fitted s f) 2-moment n (profile s f) 2 := by
    have hv' : BP.var n (fitted s f) = BP.var n (BP.high s (matched s f)) :=
      var_scale n _ hp
    have ht : avg n (fitted s f) = avg n (profile s f) :=
      (avg_scale n _ hp).trans (hm.symm.trans hm')
    rw [excess,V.errorV,V.gap,hv,← hv',BP.var,BP.var,h₀,profile_mass hf hn,ht,div_one,div_one]
    ring
  have h := diff_mom hs (profile_arc hf hn) ha le_rfl
  rw [he,← h.2,cost_eq hn hs hf hc]
  refine integral_mono h.1 (weight_int hs (profile_arc hf hn) ha) ?_
  intro x
  dsimp only
  exact mul_le_mul (le_abs_self _) (le_add_of_nonneg_left zero_le_one)
    (sq_nonneg _) (abs_nonneg _)

end Planar.JS
