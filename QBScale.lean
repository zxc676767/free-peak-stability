import QBCount

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.QB
variable {β : ℝ} {r N k : ℕ}


theorem at_end (r : ℕ) (β : ℝ) (N : ℕ) :
    target r β N N = (r:ℝ)*β*N-(N:ℝ)/72 := by
  unfold target
  by_cases e : N = 0
  · simp [e]
  field_simp
  ring

theorem Rate.remainder (h : Rate r β) (N : ℕ) :
    (N:ℝ)/72 ≤ (r:ℝ)*β*N-E r β N N ∧
    (r:ℝ)*β*N-E r β N N < (N:ℝ)/72+1 := by
  have ha := h.floor_le (le_refl N)
  have hb := floor_gt r β N N
  rw [at_end] at ha hb
  constructor <;> linarith

theorem Rate.x_square (h : Rate r β) (hn : 144 ≤ N) :
    (X r β N - 2)^2 = 18*((r:ℝ)*β*N-E r β N N) - 1/2 := by
  rw [X,add_sub_cancel_left,Real.sq_sqrt]
  have ht : (144:ℝ) ≤ N := by exact_mod_cast hn
  linarith [(h.remainder N).1]

theorem Rate.x_control (h : Rate r β) (hn : 144 ≤ N) :
    (N:ℝ)/4 ≤ X r β N ^ 2 ∧
    X r β N ^ 2 ≤ (N:ℝ)/4 + 4*X r β N + 18 := by
  have he := h.x_square hn
  obtain ⟨ha,hb⟩ := h.remainder N
  have hp : 2 ≤ X r β N := by unfold X; exact le_add_of_nonneg_right (by positivity)
  constructor <;> linarith only [ha,hb,hp,he]

theorem Rate.x_le (h : Rate r β) (hn : 144 ≤ N) :
    X r β N ≤ Real.sqrt N := by
  have ht : (144:ℝ) ≤ N := by exact_mod_cast hn
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
  have hu : 12 ≤ Real.sqrt N := by nlinarith [Real.sqrt_nonneg (N:ℝ)]
  by_contra! he
  have hx := (h.x_control hn).2
  nlinarith only [mul_pos (sub_pos.mpr he) (show 0 < X r β N+Real.sqrt N-4 by linarith),
    sq_nonneg (Real.sqrt N-12),hu,hs,hx]

theorem Rate.large (h : Rate r β) (hn : 144 ≤ N) :
    Real.sqrt N ≤ D r β N := by
  rw [D,le_div_iff₀ (X_pos _ _ _)]
  exact (mul_le_mul_of_nonneg_left (h.x_le hn) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (Nat.cast_nonneg _))

theorem end_ratio (r : ℕ) (β : ℝ) (hn : 0 < N) : (N:ℝ)/D r β N = X r β N := by
  have hx := X_pos r β N
  unfold D
  field_simp

theorem Rate.exact_end (h : Rate r β) (hn : 144 ≤ N) :
    V ((N:ℝ)/D r β N)+E r β N N=(r:ℝ)*β*N := by
  rw [end_ratio _ _ (by omega : 0 < N),V]
  linarith only [h.x_square hn]

end Planar.QB
