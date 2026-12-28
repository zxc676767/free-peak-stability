import YLShape
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YL
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s y t C : ℝ} {Y : Set (Space (m+2))}
  {G g : ℕ → Space (m+2) → ℝ} {d l : ℕ → ℝ} {E : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

variable {n : ℕ} {A W K : Set (Space n)} {r : ℝ}

/-- A small volume deficit inside a centered ball forces the center to
lie in the interior, by intersecting the approximate body with its reflection. -/
theorem reflected (ha : IsCompact A) (hw : PR.Solid W)
    (hb : closedBall 0 r ⊆ A)
    (hd : 2*delta W A < volume.real (closedBall (0 : Space n) r)) :
    0∈interior W := by
  have hi : PR.Solid (W ∩ (-W)) := by
    have hc := hw.compact.inter hw.compact.neg
    refine ⟨hc,hw.convex.inter hw.convex.neg,?_⟩
    let B := A \ W
    have hs : closedBall 0 r ⊆ (W ∩ (-W)) ∪ (B ∪ (-B)) := by
      intro x hx
      by_cases h : x∈W
      · by_cases h' : -x∈W
        · exact Or.inl ⟨h,mem_neg.mpr h'⟩
        exact Or.inr (Or.inr (mem_neg.mpr ⟨hb (by simpa using hx),h'⟩))
      exact Or.inr (Or.inl ⟨hb hx,h⟩)
    have ht : (W ∩ (-W)) ∪ (B ∪ (-B)) ⊆ (W ∩ (-W)) ∪ (A ∪ (-A)) :=
      union_subset_union (Subset.refl _) (union_subset_union diff_subset
        (fun _ hx => mem_neg.mpr (mem_neg.mp hx).1))
    have hu := (measureReal_mono (μ:=volume) hs
      (lt_of_le_of_lt (measure_mono ht) (hc.union (ha.union ha.neg)).measure_lt_top).ne).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
    rw [show volume.real (-B)=volume.real B from congrArg ENNReal.toReal (Measure.measure_neg volume B)] at hu
    have he : volume.real B ≤ delta W A := le_add_of_nonneg_left measureReal_nonneg
    linarith only [hu,he,hd]
  obtain ⟨x,hx⟩ := hi.interior_nonempty
  rw [interior_inter] at hx
  have hs : -(interior (-W)) ⊆ W := by
    intro z hz
    simpa using mem_neg.mp (interior_subset (mem_neg.mp hz))
  have hneg : -x∈interior W :=
    interior_maximal hs isOpen_interior.neg (mem_neg.mpr (by simpa using hx.2))
  have h := hw.convex.interior hx.1 hneg (show (0:ℝ)≤1/2 by norm_num)
    (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
  simpa using h

theorem inside {U V : ℕ → Set (Space n)} (hk : PR.Solid K) (hz : 0∈interior K)
    (hn : Near K U) (hu : ∀ᶠ j in atTop, PR.Solid (U j))
    (hv : ∀ᶠ j in atTop, PR.Solid (V j))
    (hd : Tendsto (fun j => delta (V j) (U j)) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, 0∈interior (V j) := by
  let P := fun j => if PR.Solid (U j) then U j else K
  have hp (j) : PR.Solid (P j) := by
    unfold P
    split
    · assumption
    · exact hk
  have he : ∀ᶠ j in atTop, U j=P j := hu.mono fun j hj => (if_pos hj).symm
  have hN : Near K P := by
    unfold Near at *
    exact hn.congr' (he.mono fun _ hj => congrArg (hausdorffDist K) hj)
  obtain ⟨r,hr,hb⟩ := PC.inner hk hz hp hN
  have hb' : 0<volume.real (closedBall (0:Space n) r) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ hr).ne'
      (isCompact_closedBall _ _).measure_lt_top.ne
  have ht := (hd.const_mul 2).eventually_lt_const ((mul_zero _).trans_lt hb')
  filter_upwards [hu,hv,hb,he,ht] with j hj hi hw he' ht'
  exact reflected hj.compact hi (he'.symm ▸ hw.2) ht'

end Planar.YL
