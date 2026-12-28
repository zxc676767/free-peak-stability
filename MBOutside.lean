import MBPair
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension
variable {n : ℕ} {C : ℕ → Set (Space n)}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem support_limit {K : Set (Space n)} (hk : IsCompact K)
    (hd : ∀ S, IsCompact S → Disjoint S K → ∀ᶠ j in atTop, Disjoint S (C j))
    {V : Lp H 2 (volume : Measure (Space n))} {f : ℕ → Space n → H}
    (hw : ∀ Z : Lp H 2 (volume : Measure (Space n)),
      Tendsto (fun j => ∫ x in C j, ⟪f j x,Z x⟫) atTop (𝓝 (∫ x, ⟪V x,Z x⟫))) :
    ∀ᵐ x, x ∉ K → V x = 0 := by
  have h (S : Set (Space n)) (hs : IsCompact S) (hs' : Disjoint S K) :
      ∀ᵐ x, x ∈ S → V x = 0 := by
    have hi := (Lp.memLp V).indicator hs.measurableSet
    let Z := hi.toLp _
    have he : (fun x => Z x) =ᵐ[volume] S.indicator (fun x => V x) := hi.coeFn_toLp
    have hz : (∫ x, ⟪V x,Z x⟫) = 0 := by
      refine tendsto_nhds_unique (hw Z) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hd S hs hs'] with j hj
      symm
      apply setIntegral_eq_zero_of_ae_eq_zero
      filter_upwards [he] with x hx hxc
      rw [hx,indicator_of_not_mem (fun hxs => Set.disjoint_left.mp hj hxs hxc),inner_zero_right]
    have hu : Z = 0 := by
      apply inner_self_eq_zero (𝕜:=ℝ) |>.mp
      rw [L2.inner_def,← hz]
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]
      by_cases ht : x∈S
      · rw [indicator_of_mem ht]
      · rw [indicator_of_not_mem ht,inner_zero_right,inner_zero_right]
    have he' : (fun x => Z x) =ᵐ[volume] fun _ => (0:H) := by rw [hu];exact Lp.coeFn_zero _ _ _
    filter_upwards [he.symm.trans he'] with x hx hxs
    rwa [indicator_of_mem hxs] at hx
  letI := hk.isClosed.isOpen_compl.locallyCompactSpace
  obtain ⟨S,hS,hU⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr (inferInstance : SigmaCompactSpace (Kᶜ : Set (Space n)))
  have hh (j) := h (S j) (hS j) (Set.disjoint_left.mpr fun x hx hxk =>
    (show x ∈ Kᶜ from hU ▸ mem_iUnion.mpr ⟨j,hx⟩) hxk)
  filter_upwards [ae_all_iff.mpr hh] with x hx hxc
  obtain ⟨j,hj⟩ := mem_iUnion.mp (show x ∈ ⋃ j, S j from hU.symm ▸ (show x ∈ Kᶜ from hxc))
  exact hx j hj

end Planar.LV
