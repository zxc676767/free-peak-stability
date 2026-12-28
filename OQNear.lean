import OQApprox

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

theorem Near.mass (h : Near A U) (ha : PR.Solid A) (hu : ∀ j, PR.Solid (U j)) :
    Tendsto (fun j => volume.real (U j)) atTop (𝓝 (volume.real A)) := by
  obtain ⟨M,hM⟩ := Tendsto.bddAbove_range h
  refine MD.volume_limit ha.compact ha.nonempty hu h (ha.compact.cthickening (r:=M+1)) ?_
  intro j x hx
  have hh := hausdorffEdist_ne_top_of_nonempty_of_bounded ha.nonempty (hu j).nonempty
    ha.compact.isBounded (hu j).compact.isBounded
  obtain ⟨y,hy,hd⟩ := exists_dist_lt_of_hausdorffDist_lt' hx
    (lt_add_of_le_of_pos (hM (mem_range_self j)) zero_lt_one) hh
  exact mem_cthickening_of_dist_le _ _ _ _ hy (by rw [dist_comm]; exact hd.le)

theorem stable (ha : PR.Solid A) (hb : PR.Solid B) (ht : t∈Icc (0:ℝ) 1) :
    PR.Solid (ON.segment A B t) := by
  rcases ht.1.eq_or_lt with he|he
  · rw [ON.segment,←he,sub_zero,one_smul,Set.zero_smul_set hb.nonempty,add_zero];exact ha
  exact solid_mix ha hb _ he

theorem segment_dist (ha : PR.Solid A) (hb : PR.Solid B) (hc : PR.Solid C)
    (hd : PR.Solid D) (ht : t∈Icc (0:ℝ) 1)
    (he : hausdorffDist A C<ε) (hf : hausdorffDist B D<ε) :
    hausdorffDist (ON.segment A B t) (ON.segment C D t)≤ε := by
  have h₁ := hausdorffEdist_ne_top_of_nonempty_of_bounded ha.nonempty hc.nonempty
    ha.compact.isBounded hc.compact.isBounded
  have h₂ := hausdorffEdist_ne_top_of_nonempty_of_bounded hb.nonempty hd.nonempty
    hb.compact.isBounded hd.compact.isBounded
  have h₃ (a b c d : Space n) (h : dist a c<ε) (h' : dist b d<ε) :
      dist ((1-t) • a+t • b) ((1-t) • c+t • d) ≤ ε := by
    rw [dist_eq_norm,add_sub_add_comm,←smul_sub,←smul_sub]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      ←dist_eq_norm,←dist_eq_norm]
    exact (add_le_add (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left h'.le ht.1)).trans_eq (by ring)
  refine hausdorffDist_le_of_mem_dist (hausdorffDist_nonneg.trans he.le) ?_ ?_
  · rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    obtain ⟨p,hp,he'⟩ := exists_dist_lt_of_hausdorffDist_lt hx he h₁
    obtain ⟨q,hq,hf'⟩ := exists_dist_lt_of_hausdorffDist_lt hy hf h₂
    exact ⟨_,Set.add_mem_add (Set.smul_mem_smul_set hp) (Set.smul_mem_smul_set hq),h₃ _ _ _ _ he' hf'⟩
  rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
  obtain ⟨p,hp,he'⟩ := exists_dist_lt_of_hausdorffDist_lt' hx he h₁
  obtain ⟨q,hq,hf'⟩ := exists_dist_lt_of_hausdorffDist_lt' hy hf h₂
  exact ⟨_,Set.add_mem_add (Set.smul_mem_smul_set hp) (Set.smul_mem_smul_set hq),
    by rw [dist_comm];exact h₃ _ _ _ _ he' hf'⟩
  
theorem Near.mix (h : Near A U) (h' : Near B V) (ha : PR.Solid A) (hb : PR.Solid B)
    (hu : ∀ j, PR.Solid (U j)) (hv : ∀ j, PR.Solid (V j)) 
    (ht : t∈Icc (0:ℝ) 1) :
    Near (ON.segment A B t) (fun j => ON.segment (U j) (V j) t) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Tendsto.eventually_lt_const (half_pos he) h,
    Tendsto.eventually_lt_const (half_pos he) h'] with j hj hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  exact (segment_dist ha hb (hu j) (hv j) ht hj hk).trans_lt (half_lt_self he)

end Planar.OQ
