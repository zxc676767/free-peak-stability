import KAAverage
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KA

/-- The one-dimensional width imbalance is bounded through the exact
identity (d+1)²-4d=(d-1)². -/
theorem imbalance {d t v δ : ℝ} (hd : 0 < d) (ht : t = 1/(d+1))
    (hv : d ≤ v) (hm : v ≤ 4*(1-t)^2*(1+δ)) :
    (d-1)^2 ≤ 4*d*δ ∧ 4*(1-t)^2 ≤ d := by
  have hp : 0 < d+1 := by positivity
  have h : 1-t = d/(d+1) := by rw [ht]; field_simp
  have e : 4*(1-t)^2*((d+1)^2) = 4*d^2 := by
    rw [h,div_pow]
    field_simp
  constructor
  · have h1 : (d+1)^2 ≤ 4*d*(1+δ) := by
      apply le_of_mul_le_mul_left _ hd
      have h2 := mul_le_mul_of_nonneg_right (hv.trans hm) (sq_nonneg (d+1))
      linarith only [h2,congrArg (fun x : ℝ => x*(1+δ)) e]
    linarith
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    linarith only [e,mul_nonneg hd.le (sq_nonneg (d-1))]

theorem numbers {d t v δ : ℝ} (hd : 0 < d) (ht : t = 1/(d+1))
    (hδ : 0 < δ) (hs : δ ≤ 1/16) (hv : d ≤ v) (hm : v ≤ 4*(1-t)^2*(1+δ)) :
    1/6 ≤ (1-t)*t ∧ v ≤ 5 ∧ v-d ≤ 4*δ ∧ |d^2-1| ≤ 100*Real.sqrt δ := by
  obtain ⟨hsq,hb⟩ := imbalance hd ht hv hm
  have hp : 0 < d+1 := by positivity
  have ht₀ : 0 < t := by rw [ht]; positivity
  have ht₁ : t ≤ 1 := by rw [ht,div_le_iff₀ hp]; linarith
  have hw : (1-t)^2 ≤ 1 := by nlinarith [mul_nonneg ht₀.le (sub_nonneg.mpr ht₁)]
  have hw' := mul_le_mul_of_nonneg_right hw hδ.le
  have hu : v ≤ 5 := by linarith only [hw,hw',hs,hm]
  refine ⟨?_,hu,by linarith only [hb,hw',hm],?_⟩
  · have e : (1-t)*t = d/(d+1)^2 := by
      have h : 1-t = d/(d+1) := by rw [ht]; field_simp
      rw [h,ht,div_mul_div_comm,mul_one,sq]
    rw [e,le_div_iff₀ (sq_pos_of_pos hp)]
    linarith only [hsq,hd,mul_le_mul_of_nonneg_left hs hd.le]
  · have hD := hv.trans hu
    have h₁ : |d-1| ≤ 5*Real.sqrt δ := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hδ.le]
      linarith only [hsq,hδ,mul_le_mul_of_nonneg_right hD hδ.le]
    rw [show d^2-1 = (d-1)*(d+1) by ring,abs_mul,abs_of_pos hp]
    refine (mul_le_mul h₁ (by linarith : d+1 ≤ 6) hp.le (by positivity)).trans ?_
    linarith only [Real.sqrt_nonneg δ]

/-- Ceiling choice with slack in the two numerical constants. -/
theorem select_mesh {δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ 1/16) :
    ∃ m : ℕ, 8/((m:ℝ)+2)*5 + 4*((m:ℝ)+2)*(4*δ) ≤ 200 * Real.sqrt δ := by
  let s := Real.sqrt δ
  have hp : 0 < s := Real.sqrt_pos_of_pos hδ
  have he : s^2 = δ := Real.sq_sqrt hδ.le
  have hb : s ≤ 1/4 := by nlinarith
  let m := ⌈1/s⌉₊
  have h₀ : 1 ≤ (m:ℝ)*s := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h₁ : (m:ℝ) < 1/s + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₂ : ((m:ℝ)-1)*s < 1 := (lt_div_iff₀ hp).mp (by linarith only [h₁])
  have h₃ : ((m:ℝ)+2)*s ≤ 2 := by linarith only [h₂,hb]
  have h₄ : 8/((m:ℝ)+2) ≤ 8*s :=
    (div_le_iff₀ (by positivity : 0 < (m:ℝ)+2)).mpr (by linarith only [h₀,hp])
  have h₅ : ((m:ℝ)+2)*δ ≤ 2*s := by
    rw [← he,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ hp.le
  refine ⟨m,?_⟩
  change 8/((m:ℝ)+2)*5 + 4*((m:ℝ)+2)*(4*δ) ≤ 200*s
  linarith only [h₄,h₅,hp]

end Planar.KA

