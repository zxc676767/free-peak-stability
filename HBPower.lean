import HBInvert

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HB
open Dimension ND BP BL Ref
variable {n m : ℕ} {s a b c u v t y p : ℝ} {x : Space (m+1)}

variable {ε : ℝ}

theorem power_small (hp : (1:ℝ)/2 < p) (C : ℝ) :
    Tendsto (fun ε => C*ε^p / Real.sqrt ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := ((Real.continuousAt_rpow_const 0 _ (Or.inr (sub_pos.mpr hp).le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))).const_mul C
  rw [Real.zero_rpow (sub_pos.mpr hp).ne',mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.rpow_sub (show 0 < t from ht),mul_div_assoc,Real.sqrt_eq_rpow]

theorem optimal_power (hs : 0 < 1 + ((m+1:ℕ):ℝ)*s)
    (h : ∃ A > 0, ∀ᶠ c : ℝ in 𝓝[>] 0, A*c ≤ FP.dist s (lawFn m s c))
    (hp : (1:ℝ)/2 < p) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ f : Space (m+1) → ℝ, Law s f ∧ V.errorV s f = ε ∧
      C*ε^p < FP.dist s f := by
  obtain ⟨A,hA,h⟩ := h
  have ht : 0 < A*((m+1:ℕ):ℝ) := by positivity
  filter_upwards [self_mem_nhdsWithin,exact_witness hs hA.le h,
    (power_small hp C).eventually (gt_mem_nhds ht)] with ε hε he h'
  obtain ⟨f,hf,he,hv⟩ := he
  exact ⟨f,hf,he,((div_lt_iff₀ (Real.sqrt_pos.mpr hε)).mp h').trans_le hv⟩

theorem modulus_not_O (hs : 0 < 1 + ((m+1:ℕ):ℝ)*s)
    (h : ∃ A > 0, ∀ᶠ c : ℝ in 𝓝[>] 0, A*c ≤ FP.dist s (lawFn m s c))
    (hp : (1:ℝ)/2 < p) :
    ¬ FP.modulus (m+1) s =O[𝓝[>] (0:ℝ)] (fun ε => ε ^ p) := by
  intro ho
  obtain ⟨C,_,hC⟩ := isBigO_iff'.mp ho
  have h₀ : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,he,f,hf,hd,hv⟩ := (h₀.and (hC.and (optimal_power hs h hp C))).exists
  have h₁ := modulus_le (Nat.succ_pos m) hs hf hd.le
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (Real.rpow_pos_of_pos hε p).le] at he
  exact (not_le.mpr hv) (h₁.trans ((le_abs_self _).trans he))

end Planar.HB
