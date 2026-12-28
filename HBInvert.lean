import HBExact

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HB
open Dimension ND BP BL Ref
variable {n m : ℕ} {s a b c u v t y p : ℝ} {x : Space (m+1)}

variable {ε A B : ℝ}

theorem modulus_le (hn : 0<n) (hs : 0 < 1+(n:ℝ)*s) {f : Space n → ℝ} (hf : Law s f)
    (he : V.errorV s f ≤ ε) : FP.dist s f ≤ FP.modulus n s ε := by
  refine le_csSup ⟨1,?_⟩ ⟨f,hf,he,rfl⟩
  rintro _ ⟨g,hg,_,rfl⟩
  obtain ⟨_,_,_,_,_,_,hh,_,hm,_⟩ := TD.attained hg hn hs
  exact (FP.upper hh hm).trans (BL.tv_le hg hh)

def adjust (n : ℕ) (s ε : ℝ) := (n:ℝ)*Real.sqrt ε/(1-(1+(n:ℝ)*s)*Real.sqrt ε)

theorem adjust_ready (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ 0 < adjust n s ε ∧
      (n:ℝ)*Real.sqrt ε ≤ adjust n s ε ∧
      (adjust n s ε / ((n:ℝ)+(1+(n:ℝ)*s)*adjust n s ε))^2 = ε := by
  have ht := (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.const_mul (1+(n:ℝ)*s)
  rw [Real.sqrt_zero,mul_zero] at ht
  have hn' : 0 < (n:ℝ) := by positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ht.eventually
    (gt_mem_nhds zero_lt_one))] with ε hε hε'
  have he : 0 < ε := hε
  have hr := Real.sqrt_pos.mpr he
  have hp : 0 < 1-(1+(n:ℝ)*s)*Real.sqrt ε := sub_pos.mpr hε'
  have hc : 0 < adjust n s ε := div_pos (mul_pos hn' hr) hp
  refine ⟨he,hc,?_,?_⟩
  · unfold adjust
    rw [le_div_iff₀ hp]
    exact mul_le_of_le_one_right (mul_pos hn' hr).le (sub_le_self _ (mul_pos hs hr).le)
  have hw : 0 < (n:ℝ)+(1+(n:ℝ)*s)*adjust n s ε := add_pos hn' (mul_pos hs hc)
  have h : adjust n s ε / ((n:ℝ)+(1+(n:ℝ)*s)*adjust n s ε) = Real.sqrt ε := by
    rw [div_eq_iff hw.ne']
    unfold adjust
    field_simp
    ring
  rw [h,Real.sq_sqrt he.le]

theorem adjust_limit (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    Tendsto (adjust n s) (𝓝[>] 0) (𝓝[>] 0) := by
  have ht := (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [Real.sqrt_zero] at ht
  have hu := (ht.const_mul (n:ℝ)).div ((ht.const_mul (1+(n:ℝ)*s)).const_sub 1) (by simp)
  rw [mul_zero,zero_div] at hu
  exact tendsto_nhdsWithin_iff.mpr ⟨hu,(adjust_ready hn hs).mono fun _ h => h.2.1⟩

theorem exact_witness (hs : 0 < 1 + ((m+1:ℕ):ℝ)*s) (ha : 0 ≤ A)
    (h : ∀ᶠ c : ℝ in 𝓝[>] 0, A*c ≤ FP.dist s (lawFn m s c)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ f : Space (m+1) → ℝ, Law s f ∧ V.errorV s f = ε ∧
      A*((m+1:ℕ):ℝ)*Real.sqrt ε ≤ FP.dist s f := by
  filter_upwards [adjust_ready (Nat.succ_pos m) hs,(adjust_limit (Nat.succ_pos m) hs).eventually h]
    with ε he hc
  obtain ⟨_,ht,hl,hv⟩ := he
  exact ⟨_,(law hs ht.le).1,(exact_gap hs ht.le).trans hv,by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl ha).trans hc⟩

theorem modulus_bound (hs : 0 < 1 + ((m+1:ℕ):ℝ)*s)
    (h : ∃ A > 0, ∀ᶠ c : ℝ in 𝓝[>] 0, A*c ≤ FP.dist s (lawFn m s c)) :
    ∃ B > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, B * Real.sqrt ε ≤ FP.modulus (m+1) s ε := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A*((m+1:ℕ):ℝ),by positivity,?_⟩
  filter_upwards [exact_witness hs hA.le h] with ε he
  obtain ⟨f,hf,he,hv⟩ := he
  exact hv.trans (modulus_le (Nat.succ_pos m) hs hf he.le)

end Planar.HB
