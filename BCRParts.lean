import BCLBase

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.BCR
variable {ι : Type*} [Fintype ι] {m d y : ι → ℝ}

def part (m d y : ι → ℝ) := ∑ i, m i*d i*max (y i) 0

theorem part_nonneg (hm : ∀ i, 0≤m i) (hd : ∀ i, 0≤d i) (y : ι → ℝ) :
    0≤part m d y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hm i) (hd i)) (le_max_right _ _)

theorem row (hm : ∀ i, 0≤m i) (hd : ∀ i, 0≤d i) (y : ι → ℝ) (i : ι) :
    m i*d i*max (y i) 0 ≤ part m d y :=
  Finset.single_le_sum (f:=fun j => m j*d j*max (y j) 0)
    (fun j _ => mul_nonneg (mul_nonneg (hm j) (hd j)) (le_max_right _ _)) (Finset.mem_univ i)

theorem part_zero (hm : ∀ i, 0≤m i) (hd : ∀ i, 0≤d i) (y : ι → ℝ) :
    part m d y=0 ↔ ∀ i, 0<m i → 0<y i → d i=0 := by
  constructor
  · intro h i hi hy
    rcases (hd i).eq_or_lt with h₀|h₀
    · exact h₀.symm
    have hp := mul_pos (mul_pos hi h₀) (hy.trans_le (le_max_left (y i) 0))
    exact False.elim (not_le.mpr hp ((row hm hd y i).trans_eq h))
  intro h
  apply Finset.sum_eq_zero
  intro i _
  rcases (hm i).eq_or_lt with h₀|h₀
  · rw [←h₀,zero_mul,zero_mul]
  rcases le_or_gt (y i) 0 with hy|hy
  · rw [max_eq_right hy,mul_zero]
  rw [h i h₀ hy,mul_zero,zero_mul]

theorem part_limit (hm : ∀ i, 0≤m i) (hd : ∀ i, 0≤d i) (Y : ℕ → ι → ℝ) :
    Tendsto (fun j => part m d (Y j)) atTop (𝓝 0) ↔
      ∀ i, 0<m i → 0<d i → Tendsto (fun j => max (Y j i) 0) atTop (𝓝 0) := by
  constructor
  · intro h i hi hu
    have hp := mul_pos hi hu
    have hh := h.div_const (m i*d i)
    rw [zero_div] at hh
    exact squeeze_zero (fun j => le_max_right _ _)
      (fun j => (le_div_iff₀ hp).mpr ((mul_comm _ _).trans_le (row hm hd (Y j) i))) hh
  intro h
  have hi (i : ι) (_ : i∈Finset.univ) :
      Tendsto (fun j => m i*d i*max (Y j i) 0) atTop (𝓝 0) := by
    rcases (hm i).eq_or_lt with h₁|h₁
    · simp only [←h₁,zero_mul]; exact tendsto_const_nhds
    rcases (hd i).eq_or_lt with h₂|h₂
    · simp only [←h₂,mul_zero,zero_mul]; exact tendsto_const_nhds
    simpa only [mul_zero] using (h i h₁ h₂).const_mul (m i*d i)
  simpa only [part,Finset.sum_const_zero] using tendsto_finset_sum Finset.univ hi

theorem sum_limit {P N : ℕ → ℝ} (hp : ∀ j, 0≤P j) (hn : ∀ j, 0≤N j) :
    Tendsto (fun j => P j + N j) atTop (𝓝 0) ↔
      Tendsto P atTop (𝓝 0) ∧ Tendsto N atTop (𝓝 0) := by
  constructor
  · intro h
    exact ⟨squeeze_zero hp (fun j => le_add_of_nonneg_right (hn j)) h,
      squeeze_zero hn (fun j => le_add_of_nonneg_left (hp j)) h⟩
  rintro ⟨h₁,h₂⟩
  simpa only [add_zero] using h₁.add h₂

end Planar.BCR
