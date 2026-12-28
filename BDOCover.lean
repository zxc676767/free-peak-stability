import BDOBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDO
open Dimension NP BCW BDW
variable {n : ℕ} {ι : Type} [Fintype ι]
  {l : ι → Dual (n+1)} {h m b a : ι → ℝ} {i : ι}
  {K : Set (Space (n+1))} {x : Space (n+1)} {t : ℝ}

/-- Outside the original half-space intersection, every point of its fan
lies on a ray through some visible face. The selected radius is the least
ratio over the negative offsets, including ties. -/
theorem visible (ha : (NI.cell l h).Nonempty)
    (hx : x∈fan (NI.cell l h)) (hn : x∉NI.cell l h) :
    ∃ i, h i<0 ∧ x∈fan (BDF.moving l h i) := by
  obtain ⟨y,hy,r,hr,he⟩ := rays (NI.convex l h) ha hx
  have hu (j : ι) : l j x ≤ r*h j := by
    rw [←he,map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hy j) hr.1
  obtain ⟨j,hj⟩ : ∃ j, h j<l j x := by
    by_contra! h
    exact hn h
  have hj' : h j<0 := lt_of_not_ge fun h =>
    not_le_of_gt hj ((hu j).trans (mul_le_of_le_one_left h hr.2))
  let S := Finset.univ.filter fun i => h i<0
  have hs (i) : i∈S ↔ h i<0 := by simp [S]
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S (fun i => l i x / h i)
    ⟨j,(hs j).mpr hj'⟩
  have hi' := (hs i).mp hi
  let u := l i x / h i
  have hr' : r≤u := (le_div_iff_of_neg hi').mpr (hu i)
  have hu' : u≤1 := (hmin j ((hs j).mpr hj')).trans
    ((div_le_iff_of_neg hj').mpr (by simpa using hj.le))
  refine ⟨i,hi',?_⟩
  rcases (hr.1.trans hr').eq_or_lt with hu₀|hu₀
  · have hz := hr.1.antisymm (hr'.trans_eq hu₀.symm)
    rw [←he,←hz,zero_smul]
    exact tip _
  have hz : u⁻¹ • x ∈ BDF.moving l h i := by
    refine ⟨fun k => ?_,?_⟩
    · rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ hu₀]
      rcases lt_or_ge (h k) 0 with hk|hk
      · exact (le_div_iff_of_neg hk).mp (hmin k ((hs k).mpr hk))
      exact (hu k).trans (mul_le_mul_of_nonneg_right hr' hk)
    rw [map_smul,smul_eq_mul,← div_eq_inv_mul,div_eq_iff hu₀.ne',mul_comm (h i)]
    exact (div_mul_cancel₀ _ hi'.ne).symm
  have H := BAP.shrink (fan_convex _) (tip _) (show u∈Icc (0:ℝ) 1 from ⟨hu₀.le,hu'⟩)
    (Set.smul_mem_smul_set (base _ hz))
  rwa [smul_inv_smul₀ hu₀.ne'] at H

theorem negative_iff (hh : ∀ i, 0≤h i) (b : ι → ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, (h+t • b) i<0 ↔ h i=0 ∧ b i<0 := by
  apply eventually_all.mpr
  intro i
  rcases (hh i).eq_or_lt with hi|hi
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0<t at ht
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,←hi,zero_add,true_and]
    exact ⟨fun h => lt_of_not_ge fun hb => not_le_of_gt h (mul_nonneg ht.le hb),
      mul_neg_of_pos_of_neg ht⟩
  have hc : Continuous (fun t : ℝ => h i+t*b i) := by fun_prop
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((hc.tendsto 0).eventually_const_lt
    (by simpa using hi : 0<h i+0*b i))] with t ht
  exact iff_of_false (not_lt.mpr ht.le) (fun hh => hi.ne' hh.1)

theorem cover (hf : Facets K l h m) (hz : 0∈K) (b a : ι → ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      (trial l h b t ∩ body l h a t) \ body l h b t ⊆ ⋃ i, cap l h b a i t := by
  obtain ⟨_,⟨p,hp⟩,_⟩ := geometry hf
  filter_upwards [NN.strict_near hp b,negative_iff (heights hf hz) b] with t ht hh
  rintro x ⟨⟨hx,ha⟩,hn⟩
  obtain ⟨i,hi,hx'⟩ := visible (show (NI.cell l (h+t • b)).Nonempty from
    ⟨p,fun i => (ht i).le⟩) hx hn
  have he := (hh i).mp hi
  apply mem_iUnion.mpr
  refine ⟨i,?_⟩
  rw [cap,if_pos he,BDF.cone_eq he.1]
  exact ⟨hx',by simpa only [he.1,zero_add] using (row l h a t x).mp ha i⟩

end Planar.BDO
