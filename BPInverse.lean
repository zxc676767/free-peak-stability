import BPParameters

/-! Uniqueness on the compact parameter interval gives continuous selections. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

theorem compact_unique {S : Set ℝ} {E : ℝ × ℝ → ℝ}
    (hc : ContinuousOn E (S ×ˢ J))
    (hu : ∀ x ∈ S, ∃! u : ℝ, u ∈ J ∧ E (x,u) = 0) :
    ∃ g : ℝ → ℝ, ContinuousOn g S ∧ ∀ x ∈ S, g x ∈ J ∧ E (x,g x) = 0 := by
  choose! g hg using fun x hx => (hu x hx).exists
  refine ⟨g,?_,hg⟩
  intro x hx
  have hmem : ∀ᶠ y in 𝓝[S] x, g y ∈ J :=
    (show ∀ᶠ y in 𝓝[S] x, y ∈ S from self_mem_nhdsWithin).mono fun y hy => (hg y hy).1
  apply (show IsCompact J from isCompact_Icc).tendsto_nhds_of_unique_mapClusterPt hmem
  intro u hu' hcluster
  rw [MapClusterPt,ClusterPt,← Filter.push_pull',map_neBot_iff] at hcluster
  let L := comap g (𝓝 u) ⊓ 𝓝[S] x
  haveI : L.NeBot := hcluster
  have hl : ∀ᶠ y in L, y ∈ S := (show ∀ᶠ y in 𝓝[S] x, y ∈ S from self_mem_nhdsWithin).filter_mono
    inf_le_right
  have h₁ : Tendsto id L (𝓝 x) := tendsto_id.mono_left (inf_le_right.trans nhdsWithin_le_nhds)
  have h₂ : Tendsto g L (𝓝 u) := tendsto_iff_comap.mpr inf_le_left
  have ht : Tendsto (fun y => (y,g y)) L (𝓝[S ×ˢ J] (x,u)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₁.prodMk_nhds h₂,hl.mono (fun y hy => ⟨hy,(hg y hy).1⟩)⟩
  have h₃ := (hc (x,u) ⟨hx,hu'⟩).tendsto.comp ht
  have he : E (x,u) = 0 := tendsto_nhds_unique_of_eventuallyEq h₃ tendsto_const_nhds
    (hl.mono fun y hy => (hg y hy).2)
  exact (hu x hx).unique ⟨hu',he⟩ (hg x hx)

theorem compact_inverse {S : Set ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f J) (hu : ∀ x ∈ S, ∃! u, u ∈ J ∧ f u = x) :
    ∃ g : ℝ → ℝ, ContinuousOn g S ∧ ∀ x ∈ S, g x ∈ J ∧ f (g x) = x := by
  have hc' : ContinuousOn (fun p : ℝ × ℝ => f p.2 - p.1) (S ×ˢ J) :=
    (hc.comp continuous_snd.continuousOn (fun _ hp => hp.2)).sub continuous_fst.continuousOn
  have hu' : ∀ x ∈ S, ∃! u, u ∈ J ∧ f u - x = 0 := by simpa only [sub_eq_zero] using hu
  simpa only [sub_eq_zero] using compact_unique hc' hu'

theorem inflate_inj (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (he : inflate x = inflate y) : x = y := by
  unfold inflate at he
  rw [div_eq_div_iff (sub_pos.mpr hx.2).ne' (sub_pos.mpr hy.2).ne'] at he
  linarith only [he]

theorem inflate_comp {S : Set ℝ} {g : ℝ → ℝ} (h : ContinuousOn g S)
    (hg : ∀ x ∈ S, g x ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (inflate ∘ g) S :=
  h.div (continuousOn_const.sub h) (fun x hx => (sub_pos.mpr (hg x hx).2).ne')

end Planar.BP

