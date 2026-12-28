import HDLowFinal

/-! Control of the scaled cutoff and all fixed distance moments. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.HD
open BP

variable {θ a : ℝ} {n : ℕ}

theorem low_residual (ht : θ ∈ Ioo (0:ℝ) 1) (hn : 0 < n) (ha : 0 < a)
    (he : avg n (BP.low 0 a) = θ*(n:ℝ)) :
    0 ≤ a - θ*(n:ℝ) ∧ a - θ*(n:ℝ) ≤ θ/(1-θ) := by
  have hp : 0 < (n:ℝ) := by positivity
  refine ⟨?_,?_⟩
  · rw [← he, ← L_one hn ha]
    exact L_nonneg _ _ ha
  have h := low_nonneg hn ha
  rw [(low_formula hn ha).2,he] at h
  apply (le_div_iff₀ (sub_pos.mpr ht.2)).mpr
  apply le_of_mul_le_mul_right _ hp
  linarith only [h]

theorem L_bound (hn : 0 < n) (ha : 0 < a)
    {C : ℝ} (hc : 0 < C) (h : a ≤ C*((n:ℝ)-a)) (k : ℕ) :
    L n k a ≤ (k.factorial:ℝ) * C^k := by
  induction k with
  | zero => simp [L_zero n ha]
  | succ k ih =>
    have hp : 0 < (n:ℝ)-a := pos_of_mul_pos_right (ha.trans_le h) hc.le
    have ht := L_step hn ha k
    have hle : L n (k+1) a ≤ ((k:ℝ)+1) * C * L n k a := by
      apply le_of_mul_le_mul_left _ hp
      have hi := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (k:ℝ)+1))
        (L_nonneg n k ha)
      linarith only [hi,ht,L_nonneg n (k+2) ha,
        mul_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ)+1) (L_nonneg n (k+1) ha)]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    apply hle.trans
    exact (mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ) ≤ ((k:ℝ)+1)*C)).trans_eq
      (by ring)

theorem residual_scale {f : ℕ → ℝ} {x C : ℝ}
    (hb : ∀ᶠ n in atTop, 0 ≤ f n - x*(n:ℝ) ∧ f n - x*(n:ℝ) ≤ C) :
    Tendsto (fun n => f n / (n:ℝ)) atTop (𝓝 x) := by
  have hi := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop C
  have ht := (tendsto_const_nhds (x:=x)).add hi
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hb,eventually_gt_atTop 0] with n hb hn
    exact (le_div_iff₀ (by positivity : (0:ℝ)<n)).mpr (sub_nonneg.mp hb.1)
  · filter_upwards [hb,eventually_gt_atTop 0] with n hb hn
    rw [div_le_iff₀ (by positivity : (0:ℝ)<n),add_mul,div_mul_cancel₀ _ (by positivity : (n:ℝ)≠0)]
    linarith only [hb.2]

variable {b : ℕ → ℝ}

theorem low_scale (ht : θ ∈ Ioo (0:ℝ) 1) (hp : ∀ᶠ n in atTop, 0 < b n)
    (he : ∀ᶠ n in atTop, avg n (BP.low 0 (b n)) = θ*(n:ℝ)) :
    Tendsto (fun n => b n / (n:ℝ)) atTop (𝓝 θ) := by
  apply residual_scale (C:=θ/(1-θ))
  filter_upwards [hp,he,eventually_gt_atTop 0] with n ha h hn
  exact low_residual ht hn ha h

theorem L_small (ht : θ ∈ Ioo (0:ℝ) 1) (hp : ∀ᶠ n in atTop, 0 < b n)
    (hx : Tendsto (fun n => b n / (n:ℝ)) atTop (𝓝 θ)) (k : ℕ) :
    Tendsto (fun n => L n k (b n) / (n:ℝ)) atTop (𝓝 0) := by
  have ht' := sub_pos.mpr ht.2
  let C := 2 / (1-θ)
  have hc : 0 < C := by unfold C;positivity
  have hi := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop ((k.factorial:ℝ) * C^k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [hp] with n ha
    exact div_nonneg (L_nonneg _ _ ha) (by positivity)
  · have he := hx.eventually_lt_const (show θ < (1+θ)/2 by linarith [ht.2])
    filter_upwards [hp,he,eventually_gt_atTop 0] with n ha h hn
    have hn' : 0 < (n:ℝ) := by positivity
    have he' := (div_lt_iff₀ hn').mp h
    have hbound : b n ≤ C*((n:ℝ)-b n) := by
      unfold C
      rw [div_mul_eq_mul_div,le_div_iff₀ ht']
      have hlt : b n < (n:ℝ) := by linarith [mul_pos ht' hn']
      linarith only [he',mul_lt_mul_of_pos_left hlt ht']
    exact div_le_div_of_nonneg_right (L_bound hn ha hc hbound k) hn'.le

end Planar.HD
