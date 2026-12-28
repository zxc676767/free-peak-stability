import BETBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BET
open Dimension ND NP NJ OP
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p : Space (m+2)}
  {F : Dir (m+2) → ℝ} {G : ℕ → Dir (m+2) → ℝ}
  {E k : ℝ} {S A B : ℕ → Set (Space (m+2))}

theorem compose {φ : ℝ → ℝ} (hc : Continuous φ) (hb : ∀ x, |φ x|≤|x|)
    (hf : MemLp F 2 (σ (m+2))) : MemLp (fun ω => φ (F ω)) 2 (σ (m+2)) := by
  refine hf.of_le (hc.measurable.comp_aemeasurable hf.1.aemeasurable).aestronglyMeasurable ?_
  filter_upwards with ω
  simpa only [Real.norm_eq_abs] using hb (F ω)

/-- A one-Lipschitz transformation fixing zero commutes with the moving
weighted average in the limit. -/
theorem moving (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) (h : BDN.Marked K p 2 F E S A B)
    (φ : ℝ → ℝ) (hc : Continuous φ) (hb : ∀ x, |φ x|≤|x|)
    (hd : ∀ x y, |φ x-φ y| ≤ |x-y|) :
    Tendsto (fun j => avg (S j) (fun ω => φ (BBC.trace (S j) (A j) (B j) ω)))
      atTop (𝓝 (avg K (fun ω => φ (F ω)))) := by
  have hφ := compose hc hb hf
  have hf' := OR.average_limit hk h.coupled.body h.coupled.nearA hi
    (Eventually.of_forall h.coupled.center) hφ
  obtain ⟨R,hR,hb'⟩ := OR.bound_power hk h.coupled.body h.coupled.nearA
    (Eventually.of_forall h.coupled.center)
  have h₁ := (trace_l1 hf h).const_mul R
  rw [mul_zero] at h₁
  let g (j : ℕ) := fun ω => φ (BBC.trace (S j) (A j) (B j) ω)
  have hl : Tendsto (fun j => OR.average (S j) (g j)-OR.average (S j) (fun ω => φ (F ω)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h₁
    filter_upwards [hb'] with j hj
    have hs := (h.stage j).body
    have hz := h.coupled.center j
    have hu := avg_int hs hz (compose hc hb (trace_mem h j))
    have hv := avg_int hs hz hφ
    have ht := (((trace_mem h j).sub hf).integrable (by norm_num)).abs
    simp only [Function.comp_apply,OR.average,g]
    rw [←integral_sub hu hv,←integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (hu.sub hv).abs
      (ht.const_mul R) fun ω => ?_)
    simp only [Pi.sub_apply,g,←mul_sub,abs_mul]
    have hp : 0≤power (S j) ω := pow_nonneg (ray hs hz (dir_nz ω)).1.le _
    rw [abs_of_nonneg hp]
    exact mul_le_mul (hj ω) (hd _ _) (abs_nonneg _) hR.le
  have hu := (hl.add hf').div_const ((m+2:ℕ):ℝ)
  simpa only [sub_add_cancel,zero_add,avg,g] using hu

theorem tail_limit (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) (h : BDN.Marked K p 2 F E S A B)
    (hk' : 0≤k) :
    Tendsto (fun j => tail (S j) (BBC.trace (S j) (A j) (B j)) k)
      atTop (𝓝 (tail K F k)) :=
  moving hk hi hf h (excess k) (by unfold excess;fun_prop) (excess_le hk') (excess_diff k)

theorem mean_limit (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) (h : BDN.Marked K p 2 F E S A B) :
    Tendsto (fun j => BBC.M (S j) (A j) (B j)) atTop (𝓝 (avg K F)) := by
  apply (moving hk hi hf h id continuous_id (fun _ => le_rfl) (fun _ _ => le_rfl)).congr
  intro j
  have ht := h.stage j
  rw [BBC.M,BBC.first_integral ht.body (h.coupled.center j) ht.left ht.right,ht.unit,mul_one]
  rfl

end Planar.BET
