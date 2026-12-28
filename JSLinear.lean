import JSCost

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


/-- The whole weighted variation distance to the mean-matched profile is
controlled linearly by the exact vertical deficit. The reverse inequality
has constant one. This statement does not use geometric stability. -/
theorem weighted_comparison (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ A > 0, ∀ᶠ f in near n s, 0<matched s f ∧
      TS.deficit n s f = V.loss n s (matched s f) ∧ 0≤excess s f ∧
      excess s f ≤ weightedCost n s (matched s f) f ∧
      2*V.tv (V.lift f) (V.flat n s (matched s f)) ≤ weightedCost n s (matched s f) f ∧
      weightedCost n s (matched s f) f ≤ A*excess s f := by
  obtain ⟨C,hC⟩ := isBigO_iff.mp (fitted_error hn hs)
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [near_data n s,near_matched hn hs one_pos,hC] with f hf hc hw
  have hp : 0≤excess s f := sub_nonneg.mpr hc.2.2
  have ht := hc.1.1
  have hm := hc.2.1
  rw [V.loss,TS.deficit,sub_right_inj] at hm
  refine ⟨ht,hc.2.1.symm,hp,excess_le_cost hn hs hf.1 ht.le hm.symm,
    tv_le_cost hn hs hf.1 ht.le,?_⟩
  rw [cost_eq hn hs hf.1 ht.le]
  rw [Real.norm_of_nonneg (weight_nn _ _ _),Real.norm_of_nonneg hp] at hw
  exact hw.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)

/-- A version with an arbitrary positive matching parameter, expressed
directly in terms of the functions defining the boundary in the main paper. -/
theorem local_linear (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ A>0, ∃ ε>0, ∀ (f : Space n → ℝ) (c : ℝ), Law s f → 0<c →
      BL.mean f = avg n (BP.high s c) → V.errorV s f<ε →
      0≤V.errorV s f-V.gap n s c ∧
      V.errorV s f-V.gap n s c ≤ weightedCost n s c f ∧
      2*V.tv (V.lift f) (V.flat n s c) ≤ weightedCost n s c f ∧
      weightedCost n s c f ≤ A*(V.errorV s f-V.gap n s c) := by
  obtain ⟨A,hA,hh⟩ := weighted_comparison hn hs
  obtain ⟨ε,hε,he⟩ := near_iff.mp hh
  refine ⟨A,hA,ε,hε,?_⟩
  intro f c hf hc hm hp
  have hv := hf.var_sharp hn hs
  have hl : 0<V.errorV s f := sub_pos.mpr (lt_of_le_of_ne hv.1
    (fun h => (high_range hn hs hc).2.ne (hm.symm.trans (hv.2.mp h))))
  have ht := (he f hf ⟨hl,hp⟩).2.2
  rw [excess,matched_eq hn hs hc hm] at ht
  exact ht

end Planar.JS
