import MDInterior
import MDSelect

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.MD
open Dimension

variable {n : ℕ} {R : ℝ} {A K S : Set (Space n)}
    {C : ℕ → Set (Space n)}

/-- Outside the null boundary the membership indicators are eventually
constant. The limit is allowed to have empty interior. -/
theorem membership (hk : IsCompact K) (hn : K.Nonempty)
    (hc : ∀ j, PR.Solid (C j))
    (ht : Tendsto (fun j => hausdorffDist K (C j)) atTop (𝓝 0)) :
    ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ C j ↔ x ∈ K := by
  have hz : ∀ᵐ x ∂volume, x ∉ frontier K := by
    rw [ae_iff]
    simpa only [not_not, setOf_mem_eq] using (convex_limit hk hn hc ht).addHaar_frontier volume
  filter_upwards [hz] with x hx
  by_cases hm : x ∈ K
  · have hi : x ∈ interior K := by
      by_contra ho
      exact hx ⟨subset_closure hm,ho⟩
    filter_upwards [inside hk hn hc ht isCompact_singleton (singleton_subset_iff.mpr hi)] with j hj
    exact iff_of_true (interior_subset (hj (mem_singleton x))) hm
  have hd : Disjoint {x} K := Set.disjoint_singleton_left.mpr hm
  filter_upwards [outside hk hn hc ht isClosed_singleton hd] with j hj
  exact iff_of_false (Set.disjoint_singleton_left.mp hj) hm

/-- Every fixed locally integrable test on the common ambient compact
set passes to the Hausdorff limit of convex bodies. -/
theorem integral_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Space n → E} (hk : IsCompact K) (hn : K.Nonempty)
    (hc : ∀ j, PR.Solid (C j))
    (ht : Tendsto (fun j => hausdorffDist K (C j)) atTop (𝓝 0))
    (ha : MeasurableSet A) (hb : ∀ j, C j ⊆ A) (hg : IntegrableOn g A) :
    Tendsto (fun j => ∫ x in C j, g x) atTop (𝓝 (∫ x in K, g x)) := by
  have hm (j) := (hc j).compact.measurableSet
  simp_rw [← integral_indicator (hm _),← integral_indicator hk.measurableSet]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖A.indicator g x‖)
    (Eventually.of_forall fun j => ((integrable_indicator_iff (hm j)).mpr (hg.mono_set (hb j))).1)
    (Eventually.of_forall fun j => Eventually.of_forall fun x => ?_) ((integrable_indicator_iff ha).mpr hg).norm ?_
  · change ‖(C j).indicator g x‖ ≤ ‖A.indicator g x‖
    by_cases hx : x ∈ C j
    · rw [indicator_of_mem hx,indicator_of_mem (hb j hx)]
    rw [indicator_of_not_mem hx,norm_zero]
    exact norm_nonneg _
  filter_upwards [membership hk hn hc ht] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [hx] with j hj
  simp only [indicator,hj]

theorem volume_limit (hk : IsCompact K) (hn : K.Nonempty)
    (hc : ∀ j, PR.Solid (C j))
    (ht : Tendsto (fun j => hausdorffDist K (C j)) atTop (𝓝 0))
    (ha : IsCompact A) (hb : ∀ j, C j ⊆ A) :
    Tendsto (fun j => volume.real (C j)) atTop (𝓝 (volume.real K)) := by
  have hg : IntegrableOn (fun _ : Space n => (1:ℝ)) A :=
    integrableOn_const.mpr (Or.inr ha.measure_lt_top)
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    integral_limit hk hn hc ht ha.measurableSet hb hg

end Planar.MD
