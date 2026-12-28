import QCOpt

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZZ
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {n : ℕ} [Nontrivial (Space n)] {K : Set (Space n)}
  {S H : ℕ → Set (Space n)} {F : Dir n → ℝ} {d p : ℕ → ℝ}

/-- A moving sequence of translations reaching the optimal affine price
gives a minimizer with zero scalar component. -/
theorem attain (h : QC.Motion K S H d F) (hp : Tendsto p atTop (𝓝 (QC.best K F)))
    (he : ∀ᶠ j in atTop, ∃ w, delta (S j) (shell (H j) w 1)/d j ≤ p j) :
    ∃ x, QC.best K F=QC.cost K F 0 x := by
  let V := fun j w => delta (S j) (shell (H j) w 1)/d j ≤ p j
  have hi (j) : ∃ w, (∃ v, V j v) → V j w := by
    by_cases hj : ∃ v, V j v
    · obtain ⟨v,hv⟩ := hj
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun h' => (hj h').elim⟩
  choose Z hZ using hi
  have hz : ∀ᶠ j in atTop, V j (Z j) := he.mono fun j hj => hZ j hj
  have hb : ∀ᶠ j in atTop, delta (S j) (shell (H j) (Z j) 1)/d j ≤ QC.best K F+1 := by
    filter_upwards [hz,hp.eventually_lt_const (lt_add_one _)] with j hj ht
    exact le_trans hj ht.le
  obtain ⟨q,b,x,hq,ht,_,hl⟩ := h.compact (k:=fun _ => 1) (Z:=Z) (fun _ => one_pos) hb
  have h₀ : b=0 := tendsto_nhds_unique ht (by simp)
  subst b
  exact ⟨x,le_antisymm (h.best_le _ _) (le_of_tendsto_of_tendsto hl
    (hp.comp hq.tendsto_atTop) (hq.tendsto_atTop.eventually hz))⟩

end Planar.ZZ
