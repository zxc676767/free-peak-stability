import BELNormalize
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEL
open Dimension ND NP NJ OP OQ Ref
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p z : Space (m+2)}
    {s r t y ε : ℝ} {f : Space (m+2) → ℝ}
    {U W : ℕ → Set (Space (m+2))} {Z : ℕ → Space (m+2)}
    {F : ℕ → Space (m+2) → ℝ} {D : ℕ → ℝ}

/-- Coordinates of the whole peak set using exactly the same spatial
normalization as the level at height y. -/
def peakAt (f : Space (m+2) → ℝ) (y : ℝ) (p : Space (m+2)) :=
  (fun x => p+OR.multiplier (level f y) • x) '' level f 0

theorem peak_near (hk : PR.Solid K) (h : Near K (fun j => level (F j) y))
    (hf : ∀ j, PR.Solid (level (F j) y)) (h₀ : ∀ j, 0∈level (F j) 0)
    (hw : ∀ j, level (F j) 0 ⊆ closedBall 0 (D j)) (hd : Tendsto D atTop (𝓝 0))
    (p : Space (m+2)) :
    Near {p} (fun j => peakAt (F j) y p) := by
  have ht : Tendsto (fun j => OR.multiplier (level (F j) y)) atTop (𝓝 (OR.multiplier K)) :=
    ((h.mass hk hf).rpow_const (p:=1/((m+2:ℕ):ℝ)) (Or.inl hk.pos.ne')).inv₀
      (OR.vol_pos hk).ne'
  have hb := ht.norm.mul hd
  rw [mul_zero] at hb
  refine squeeze_zero (fun _ => hausdorffDist_nonneg) (fun j => ?_) hb
  have hj : 0≤D j := by simpa using mem_closedBall.mp (hw j (h₀ j))
  have hp := mul_nonneg (norm_nonneg (OR.multiplier (level (F j) y))) hj
  refine hausdorffDist_le_of_mem_dist hp ?_ ?_
  · intro x hx
    rw [mem_singleton_iff] at hx
    subst x
    exact ⟨p,⟨0,h₀ j,by simp⟩,by rw [dist_self];exact hp⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨p,mem_singleton _,?_⟩
  dsimp only
  rw [dist_comm,dist_self_add_right,norm_smul]
  exact mul_le_mul_of_nonneg_left (by simpa using mem_closedBall.mp (hw j hx)) (norm_nonneg _)

end Planar.BEL
