import BEIBound
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEI
open Dimension NI ND NP NJ ON OQ
variable {m : ℕ} {K A X : Set (Space (m+2))} {M τ t R : ℝ}
  {U V : ℕ → Set (Space (m+2))}

theorem bounded (hk : PR.Solid K) (hu : ∀ j, PR.Solid (U j)) (ha : Near K U) :
    ∃ R, ∀ j, U j ⊆ closedBall 0 R := by
  obtain ⟨M,hM⟩ := Tendsto.bddAbove_range ha
  obtain ⟨R,hR⟩ := (hk.compact.cthickening (r:=M+1)).isBounded.subset_closedBall 0
  refine ⟨R,fun j x hx => hR ?_⟩
  have hh := hausdorffEdist_ne_top_of_nonempty_of_bounded hk.nonempty (hu j).nonempty
    hk.compact.isBounded (hu j).compact.isBounded
  obtain ⟨y,hy,hd⟩ := exists_dist_lt_of_hausdorffDist_lt' hx
    (lt_add_of_le_of_pos (hM (mem_range_self j)) zero_lt_one) hh
  exact mem_cthickening_of_dist_le _ _ _ _ hy (by rw [dist_comm];exact hd.le)

theorem control (hk : PR.Solid K) (hu : ∀ j, PR.Solid (U j))
    (hv : ∀ j, PR.Solid (V j)) (ha : Near K U) (h₁ : ∀ j, volume.real (U j)=1)
    (h₀ : ∀ j, 0∈V j)
    (hz : Tendsto (fun j => BEM.lin (U j) (V j)/((m+2:ℕ):ℝ)) atTop (𝓝 1)) :
    ∃ R, ∀ j, V j ⊆ closedBall 0 R := by
  obtain ⟨R,hR⟩ := bounded hk hu ha
  obtain ⟨M,hM⟩ := hz.bddAbove_range
  have ht : Tendsto (fun t : ℝ => (1+t*M)^(m+2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (show Continuous (fun t : ℝ => (1+t*M)^(m+2)) by fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0) |>.tendsto
  obtain ⟨t,ht',he⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually_lt_const (by norm_num : (1:ℝ)<2))).exists
  refine ⟨(R+R)/t,fun j => radius_bound (hu j) (h₁ j) (hR j) (hv j) (h₀ j) ht' ?_⟩
  exact (sum_bound (hu j) (h₁ j) (hv j) ht' (hM (mem_range_self j))).trans_lt he

theorem close (K X : Set (Space (m+2))) (ht : 0<t) :
    ∃ p, ∀ q, hausdorffDist K (center X p) ≤ hausdorffDist K (center X q)+t := by
  let f := fun p => hausdorffDist K (center X p)
  have hb : BddBelow (range f) := ⟨0,by rintro _ ⟨p,rfl⟩;exact hausdorffDist_nonneg⟩
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := exists_lt_of_csInf_lt (range_nonempty f)
    (lt_add_of_pos_right _ ht)
  exact ⟨p,fun q => hp.le.trans (add_le_add (csInf_le hb (mem_range_self q)) le_rfl)⟩

end Planar.BEI
