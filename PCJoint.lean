import PCMoving
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open NJ OQ OX
variable {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {d l a₀ b₀ : ℕ → ℝ} {E : ℝ} {R₀ : ℕ → Trial m}
  {F : Dir (m+2) → ℝ}


/-- The lower constant is uniform along a recovery sequence, including
arbitrary changes of polytope, combinatorics, and relative step sizes. -/
theorem recovery_distance (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : Good 2 F) (hi : Nonaffine Y F)
    (hr : Recovery Y 0 2 F E d R₀) (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R₀ j).A (R₀ j).B + l j • ((2:ℝ) • (R₀ j).B)) :
    ∃ c>0, ∀ᶠ j in atTop, c*(l j*d j)≤FP.dist s (G j) := by
  obtain ⟨k,hk',hu⟩ := uniform_probe (by omega) hs
  by_contra h
  let ε := fun j : ℕ => 1/((j:ℝ)+1)
  have he (j) : 0<ε j := by unfold ε; positivity
  have hj (j : ℕ) : ∃ i≥j, l i<1 ∧ (∀ y≥0, level (G i) y=T s y •
      OQ.mid (R₀ i).A (R₀ i).B + l i • ((2:ℝ) • (R₀ i).B)) ∧
      ∃ z : Space (m+2), ∃ a∈Ioo (1:ℝ) 2, ∃ b∈Ioo (3:ℝ) 4,
        delta (chart (level (G i) a) z) (chart (level (G i) b) z)<ε j*(l i*d i) := by
    by_contra hn
    apply h
    refine ⟨k*ε j,mul_pos hk' (he j),?_⟩
    filter_upwards [eventually_ge_atTop j,hl'.eventually_lt_const zero_lt_one,hG] with i hij h₁ h₂
    rw [mul_assoc]
    apply hu _ h₂.1 _ (mul_pos (he j) (mul_pos (hl i) (hd i)))
    intro z a ha b hb
    exact le_of_not_gt fun h₃ => hn ⟨i,hij,h₁,h₂.2,z,a,ha,b,hb,h₃⟩
  choose p hp h₁ h₂ z a ha b hb hδ using hj
  apply axis_gap (G:=G) (z:=z) hk hz hf hi hr hd hd' hl hl'
    (tendsto_atTop_mono hp tendsto_id) h₁ h₂ ha hb
  exact squeeze_zero (fun j => div_nonneg (delta_nn ..) (mul_pos (hl _) (hd _)).le)
    (fun j => (div_le_iff₀ (mul_pos (hl _) (hd _))).mpr (hδ j).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end Planar.PC