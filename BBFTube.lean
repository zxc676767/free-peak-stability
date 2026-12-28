import BBFShadow
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBF
open Dimension ND NP NJ BAP BAV
variable {n : ℕ} {ε η t : ℝ}


variable {ι : Type*} [Finite ι] (l : ι → Dual (n+1)) (b : ι → ℝ)

/-- At a point of this open set, only inequality `i` can be active, and
its signed slack is strictly smaller than that of any other inequality. -/
def uniqueZone (i : ι) :=
  {x : Space (n+1) | ∀ j, j ≠ i → l j x - b j < l i x - b i ∧ l j x < b j}

theorem zone_open (i : ι) : IsOpen (uniqueZone l b i) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → l j y - b j < l i y - b i ∧ l j y < b j
  apply eventually_all.mpr
  intro j
  by_cases h : j=i
  · exact Eventually.of_forall (fun _ f => False.elim (f h))
  have h₁ : ∀ᶠ y in 𝓝 x, l j y - b j < l i y - b i :=
    (isOpen_lt ((l j).continuous.sub continuous_const)
      ((l i).continuous.sub continuous_const)).mem_nhds (hx j h).1
  have h₂ := ((l j).continuous.tendsto x).eventually_lt_const (hx j h).2
  exact (h₁.and h₂).mono (fun _ hy _ => hy)

omit [Finite ι] in
theorem zone_disjoint {i j : ι} (h : i≠j) : Disjoint (uniqueZone l b i) (uniqueZone l b j) := by
  exact Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge (hx j h.symm).1.le (hy i h).1

variable {K : Set (Space (n+1))} {q : Space (n+1)} {i : ι} {e : NI.Chart n}
  (hk : ∀ x, x∈K ↔ ∀ j, l j x ≤ b j) (he : ∀ x, (e x).1=l i x) (hq : l i q = b i)
  (hs : ∀ j, j ≠ i → l j q < b j)

include hk he hq hs in
omit [Finite ι] in
theorem shrunk_face_zone (ht : t∈Ioo (0:ℝ) 1) (y : Space n)
    (hy : y∈t • shadow K e q) : q+e.symm (0,y)∈uniqueZone l b i := by
  obtain ⟨u,hu,rfl⟩ := hy
  have hv : e.symm (0,t•u) = t • e.symm (0,u) := by rw [←map_smul];simp
  have h₀ : l i (e.symm (0,u))=0 := by rw [←he,e.apply_symm_apply]
  rw [hv]
  intro j hj
  have h₁ := (hk _).mp (show q+e.symm (0,u)∈K from hu) j
  rw [map_add] at h₁
  have h₂ := hs j hj
  have h₃ : l j (q+t • e.symm (0,u)) < b j := by
    rw [map_add,map_smul,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left h₁ ht.1.le,
      mul_lt_mul_of_pos_left h₂ (sub_pos.mpr ht.2)]
  refine ⟨?_,h₃⟩
  rw [map_add (l i),map_smul,hq,h₀,smul_zero,add_zero,sub_self]
  exact sub_neg.mpr h₃

theorem thickening {F : Set (Space n)} {U : Set (Space (n+1))}
    (hf : IsCompact F) (hu : IsOpen U) (hs : ∀ y∈F, q+e.symm (0,y)∈U) :
    ∃ a : ℝ, 0 < a ∧ ∀ x∈window e F a, q+x∈U := by
  let f := fun p : Split n => q + e.symm p
  have ho := hu.preimage (show Continuous f from continuous_const.add e.symm.continuous)
  have hz : ({0} : Set ℝ) ×ˢ F ⊆ f ⁻¹' U := by
    rintro ⟨s,y⟩ ⟨hs',hy⟩
    change s=0 at hs'
    subst s
    exact hs y hy
  obtain ⟨V,W,hV,_,hv,hw,ht⟩ := generalized_tube_lemma isCompact_singleton hf ho hz
  obtain ⟨a,ha,h⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hv (mem_singleton 0)))
  refine ⟨a/2,half_pos ha,?_⟩
  intro x hx
  have hp : (e x).1∈Metric.ball 0 a := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr hx.1).trans_lt (half_lt_self ha)
  have hy : f (e x)∈U := ht (show e x∈V ×ˢ W from ⟨h hp,hw hx.2⟩)
  simpa [f] using hy

include hk he hq in
theorem window_in_zone {F : Set (Space n)} {a : ℝ}
    (h : ∀ x∈window e F a, q+x∈uniqueZone l b i) :
    window e F a ⊆ interior (planarZone e (NJ.center K q)) := by
  have hu : window e F a ⊆ (fun x => q+x) ⁻¹' uniqueZone l b i := fun _ hx => h _ hx
  apply hu.trans
  apply interior_maximal _ ((zone_open l b i).preimage (continuous_const.add continuous_id))
  intro x hx hn
  change q+x∈K
  rw [hk]
  intro j
  by_cases hj : j=i
  · subst j
    rw [map_add,hq,←he]
    exact add_le_of_nonpos_right hn
  exact (hx j hj).2.le

end Planar.BBF