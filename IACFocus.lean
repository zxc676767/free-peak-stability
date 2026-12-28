import IACAligned
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}

variable {J : ℕ → Set (Space n)} {a : ℕ → ℝ} {r : ℝ}

/-- The contracting inclusion bounds the focus, even if the focus does not
belong to the individual bodies. -/
theorem focus_compact (h : OP.Aligned K S H J d F)
    (hm : ∀ᶠ j in atTop, a j∈Ioo (0:ℝ) 1 ∧ ∀ x∈H j, a j • x + (1-a j) • Z j ∈ S j) :
    ∀ᶠ j in atTop, (1-a j) • Z j ∈ K + closedBall 0 1 := by
  obtain ⟨_,_,hss⟩ := PC.inner h.body h.center h.right h.nearB
  filter_upwards [hm,hss,h.nearA.eventually_lt_const zero_lt_one] with j hj hj' ht
  have hu : (1-a j) • Z j ∈ S j := by
    simpa only [smul_zero,zero_add] using hj.2 0 (interior_subset hj'.1)
  have hd := hausdorffEdist_ne_top_of_nonempty_of_bounded h.body.nonempty (h.left j).nonempty
      h.body.compact.isBounded (h.left j).compact.isBounded
  obtain ⟨y,hy,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hu ht hd
  exact ⟨y,hy,(1-a j) • Z j-y,by
    rw [mem_closedBall,dist_zero_right,←dist_eq_norm,dist_comm]; exact hxy.le,add_sub_cancel _ _⟩

/-- A fixed support test at a limiting normal cancels the contracted support.
No positive clearance of the focus is used. -/
theorem focus_mem (h : OP.Aligned K S H J d F)
    (ha : Tendsto a atTop (𝓝 r)) (hr : r∈Ioo (0:ℝ) 1)
    (hm : ∀ᶠ j in atTop, a j∈Ioo (0:ℝ) 1 ∧ ∀ x∈H j, a j • x + (1-a j) • Z j ∈ S j)
    {l : ℕ → ℕ} (hl : StrictMono l) (hz : Tendsto (Z ∘ l) atTop (𝓝 x)) :
    x∈K := by
  by_contra hx
  obtain ⟨q,c,hq,hc⟩ := geometric_hahn_banach_closed_point h.body.convex h.body.compact.isClosed hx
  obtain ⟨y,hy,he,_⟩ := sup_bound h.body q
  have h₁ := Near.support_limit h.body h.left h.nearA (tendsto_const_nhds (x:=q))
  have h₂ := Near.support_limit h.body h.right h.nearB (tendsto_const_nhds (x:=q))
  have hs := hl.tendsto_atTop
  have hv : r*supVal K q+(1-r)*q x ≤ supVal K q := by
    refine le_of_tendsto_of_tendsto
      (((ha.comp hs).mul (h₂.comp hs)).add (((ha.const_sub 1).comp hs).mul
        ((q.continuous.tendsto x).comp hz))) (h₁.comp hs) ?_
    filter_upwards [hs.eventually hm] with j hj
    obtain ⟨z,hz',he',_⟩ := sup_bound (h.right (l j)) q
    have hu := sup_mem (h.left (l j)) (hj.2 z hz') q
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,←he'] at hu
    exact hu
  have hq' : supVal K q<q x := he.trans_lt ((hq _ hy).trans hc)
  linarith only [hv,mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr hq')]

theorem focus (h : OP.Aligned K S H J d F)
    (ha : Tendsto a atTop (𝓝 r)) (hr : r∈Ioo (0:ℝ) 1)
    (hm : ∀ᶠ j in atTop, a j∈Ioo (0:ℝ) 1 ∧ ∀ x∈H j, a j • x + (1-a j) • Z j ∈ S j) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∃ p∈K, Tendsto (Z ∘ l) atTop (𝓝 p) := by
  obtain ⟨y,_,l,hl,hy⟩ := (h.body.compact.add (isCompact_closedBall 0 1)).tendsto_subseq'
    (x:=fun j => (1-a j) • Z j) (focus_compact h hm).frequently
  have hu := (((ha.const_sub 1).inv₀ (sub_pos.mpr hr.2).ne').comp hl.tendsto_atTop).smul hy
  have hz : Tendsto (Z ∘ l) atTop (𝓝 ((1-r)⁻¹ • y)) := by
    refine hu.congr' ?_
    filter_upwards [hl.tendsto_atTop.eventually hm] with j hj
    exact inv_smul_smul₀ (sub_pos.mpr hj.1.2).ne' (Z (l j))
  exact ⟨l,hl,_,focus_mem h ha hr hm hl hz,hz⟩

end Planar.IAC
