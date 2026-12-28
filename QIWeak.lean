import QIIntervals

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
variable {m n : ℕ}

theorem compact_Ioc_sandwich {K G : Set ℝ} (hg : IsOpen G) (hk : IsCompact K)
    (hkg : K ⊆ G) :
    ∃ (t : Finset K) (a b : K → ℝ), K ⊆ (⋃ i ∈ t, Ioc (a i) (b i)) ∧
      (⋃ i ∈ t, Ioc (a i) (b i)) ⊆ G := by
  have h (x : K) : ∃ l u, x.val ∈ Ioo l u ∧ Ioc l u ⊆ G := by
    obtain ⟨l,u,hx,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hg.mem_nhds (hkg x.property))
    obtain ⟨b,hl,hr⟩ := exists_between hx.2
    exact ⟨l,b,⟨hx.1,hl⟩,fun _ hy => hs ⟨hy.1,lt_of_le_of_lt hy.2 hr⟩⟩
  choose a b hmem hsub using h
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover (fun i => Ioo (a i) (b i)) (fun i => isOpen_Ioo)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩)
  refine ⟨t,a,b,ht.trans ?_,?_⟩
  · exact iUnion₂_mono fun _ _ => Ioo_subset_Ioc_self
  exact iUnion₂_subset fun i _ => hsub i

def asProb (μ : Measure ℝ) (h : IsProbabilityMeasure μ) : ProbabilityMeasure ℝ := ⟨μ,h⟩

/-- Distribution functions determine weak convergence. We use finite unions of
half-open intervals to approximate open sets from within. -/
theorem weak_of_cdf {P : ℕ → Measure ℝ} {μ : Measure ℝ}
    (hp : ∀ j, IsProbabilityMeasure (P j)) (hm : IsProbabilityMeasure μ)
    (h : ∀ x : ℝ, Tendsto (fun j => (P j).real (Iic x)) atTop (𝓝 (μ.real (Iic x)))) :
    Tendsto (fun j => asProb (P j) (hp j)) atTop
      (𝓝 (asProb μ hm)) := by
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hg
  change (μ G).toNNReal ≤ liminf (fun j => (P j G).toNNReal) atTop
  apply ENNReal.coe_le_coe.mp
  rw [ENNReal.coe_toNNReal (measure_ne_top _ _),hg.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hkg => iSup_le fun hk => ?_
  obtain ⟨t,a,b,hk',hg'⟩ := compact_Ioc_sandwich hg hk hkg
  let U := ⋃ i ∈ t, Ioc (a i) (b i)
  have hu : Tendsto (fun j => (P j U).toNNReal) atTop (𝓝 (μ U).toNNReal) :=
    NNReal.tendsto_coe.mp (cdf_cover hp hm h t a b)
  refine le_trans (measure_mono (μ:=μ) hk') ?_
  rw [← ENNReal.coe_toNNReal (measure_ne_top μ U),ENNReal.coe_le_coe,← hu.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun j =>
    ENNReal.toNNReal_mono (measure_ne_top _ _) (measure_mono hg')) (hv:=?_)
  refine isCoboundedUnder_ge_of_le _ (x:=1) (fun j => ?_)
  have hl : P j G ≤ 1 := by simpa using measure_mono (μ:=P j) (subset_univ G)
  simpa using ENNReal.toNNReal_mono ENNReal.one_ne_top hl

end Planar.QP
