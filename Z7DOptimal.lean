import Z7DGap

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7D
open QP JH QC
variable {n : ℕ} {a b t L : ℝ}


/-- Explicit quantifiers for sharp order. We can insist on any relative
separation of the CLT scale from the deficit, any upper bound on the
deficit, and any lower bound on the dimension. -/
theorem no_sublinear_replacement {r : ℝ → ℝ}
    (hr : Tendsto (fun d => r d / d) (𝓝[>] (0:ℝ)) (𝓝 0))
    (C : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, m ≤ n ∧ 0 < n ∧ ∃ f : Dimension.Space n → ℝ,
      ND.Law 0 f ∧ 0 < BL.variance f ∧ 1-BL.variance f/n ∈ Ioo (0:ℝ) ε ∧
      1/Real.sqrt n < ε*(1-BL.variance f/n) ∧
      C*(1/Real.sqrt n + r (1-BL.variance f/n)) < QC.kol f := by
  obtain ⟨k,d₀,hk,hd₀,hd₁,hh⟩ := prescribed_deficit
  have ht := hr.const_mul C
  rw [mul_zero] at ht
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, d ∈ Ioo (0:ℝ) (min d₀ ε) :=
    Ioo_mem_nhdsGT (lt_min hd₀ hε)
  obtain ⟨d,hd,h⟩ := (hsmall.and (ht.eventually (gt_mem_nhds (half_pos hk)))).exists
  have hd' : d ∈ Ioo (0:ℝ) d₀ := ⟨hd.1,(lt_min_iff.mp hd.2).1⟩
  change C*(r d/d) < k/2 at h
  rw [← mul_div_assoc,div_lt_iff₀ hd.1] at h
  have hg := JH.sqrt_inv.const_mul C
  rw [mul_zero] at hg
  obtain ⟨n,⟨hm,hn⟩,⟨hn₁,hn₂⟩,f,hf,hv,hg'⟩ := (((eventually_ge_atTop m).and
    (eventually_gt_atTop 0)).and (((JH.sqrt_inv.eventually (gt_mem_nhds (mul_pos hε hd.1))).and
    (hg.eventually (gt_mem_nhds (mul_pos (half_pos hk) hd.1)))).and (hh d hd'))).exists
  have hp : (0:ℝ) < n := by positivity
  refine ⟨n,hm,hn,f,hf,?_,?_⟩
  · rw [hv]
    exact mul_pos (sub_pos.mpr (hd'.2.trans_le hd₁)) hp
  rw [hv,mul_div_cancel_right₀ _ hp.ne',sub_sub_cancel]
  refine ⟨⟨hd.1,(lt_min_iff.mp hd.2).2⟩,hn₁,?_⟩
  change C*(1/Real.sqrt n) < k/2*d at hn₂
  linarith only [h,hn₂,hg']


end Planar.Z7D
