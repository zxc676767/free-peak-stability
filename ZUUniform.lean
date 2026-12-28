import ZUNorms

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZU
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s u d₀ y z : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {f : Space (m+2) → ℝ}
  {d l a b : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

theorem uniform (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (x : Space (m+2)) :
    ∃ C>0, ∀ᶠ j in atTop, ∀ y z : ℝ, 0<y → 0<z →
      observed s (l j) (d j) (G j) x y z ≤ C := by
  let C := |QC.cost Y F 0 x|+1
  have hc : 0<C := by unfold C;positivity
  let P := fun j y z => observed s (l j) (d j) (G j) x y z ≤ C
  have aux (j) : ∃ a b : ℝ, 0<a ∧ a<b ∧ (P j a b → ∀ y z : ℝ, 0<y → y<z → P j y z) := by
    by_cases h : ∀ y z : ℝ, 0<y → y<z → P j y z
    · exact ⟨1,2,one_pos,by norm_num,fun _ => h⟩
    push_neg at h
    obtain ⟨a,b,ha,hb,he⟩ := h
    exact ⟨a,b,ha,hb,fun h => (he h).elim⟩
  choose a b ha hb hp using aux
  have h := moved_limit hk hz hf hr hd hd' hl hG x ha hb
  have hC : QC.cost Y F 0 x<C := (le_abs_self _).trans_lt (lt_add_one _)
  refine ⟨C,hc,?_⟩
  filter_upwards [h.eventually_lt_const hC] with j hj
  intro y z hy hz'
  rcases lt_trichotomy y z with he|rfl|he
  · exact hp j hj.le y z hy he
  · rw [observed_same]
    exact hc.le
  rw [observed_symm]
  exact hp j hj.le z y hz' he

end Planar.ZU
