import BCNCharts

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Classical Pointwise
namespace Planar.BCN
open Dimension NP BAP
variable {n : ℕ} {ι : Type*} {K : Set (Space (n+1))}
  {l : ι → Dual (n+1)} {h : ι → ℝ} {q : ι → Space (n+1)}

/-- Interpolate from a strictly feasible point to a witness violating only
the indicated inequality. The other inequalities stay strict at the hit. -/
theorem crossing {a b : Space (n+1)} {i : ι} (ha : ∀ j, l j a<h j)
    (hb : ∀ j, j≠i → l j b≤h j) (hi : h i<l i b) :
    ∃ x, l i x=h i ∧ ∀ j, j≠i → l j x<h j := by
  let t := (h i-l i a)/(l i b-l i a)
  have hp := sub_pos.mpr ((ha i).trans hi)
  have ht : 0<t := div_pos (sub_pos.mpr (ha i)) hp
  have ht' : t<1 := (div_lt_one hp).mpr (sub_lt_sub_right hi _)
  refine ⟨(1-t) • a+t • b,?_,?_⟩
  · have he : t*(l i b-l i a)=h i-l i a := div_mul_cancel₀ _ hp.ne'
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    linarith only [he]
  intro j hj
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (ha j) (sub_pos.mpr ht'))
    (mul_le_mul_of_nonneg_left (hb j hj) ht.le)).trans_eq (by ring)

/-- For a full-dimensional body, deleting any one necessary inequality
gives both a nonzero normal and a point lying on exactly that facet. -/
theorem irredundant (hK : PR.Solid K) (hk : ∀ x, x∈K ↔ ∀ i, l i x≤h i)
    (hirr : ∀ i, ∃ x, (∀ j, j≠i → l j x≤h j) ∧ h i<l i x) :
    ∃ q : ι → Space (n+1), (∀ i, l i (q i)=h i) ∧
      (∀ i j, j≠i → l j (q i)<h j) ∧ ∀ i, l i≠0 := by
  obtain ⟨a,ha⟩ := hK.interior_nonempty
  choose b hb hi using hirr
  have hn (i) : l i≠0 := by
    intro he
    have hu := ((hk a).mp (interior_subset ha) i).trans_lt (hi i)
    rw [he,ContinuousLinearMap.zero_apply,ContinuousLinearMap.zero_apply] at hu
    exact lt_irrefl _ hu
  have hs (i) : l i a<h i := by
    obtain ⟨e,he,_⟩ := NI.chart_exists (hn i)
    obtain ⟨x,hx,he',_⟩ := sup_bound hK (l i)
    exact (strict hK ha he).trans_le (he'.trans_le ((hk x).mp hx i))
  choose q hq hw using fun i => crossing hs (hb i) (hi i)
  exact ⟨q,hq,hw,hn⟩

end Planar.BCN

