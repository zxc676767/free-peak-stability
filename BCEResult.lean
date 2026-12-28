import BCEGame
import Mathlib.Topology.Semicontinuous

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.BCE

/-- Compactness applied to the nested, closed superlevel sets. -/
theorem compact_max {X : Type*} [TopologicalSpace X] [T2Space X]
    {S : Set X} (hc : IsCompact S) (hne : S.Nonempty)
    {f : X → ℝ} (hu : UpperSemicontinuousOn f S) :
    ∃ x ∈ S, ∀ z ∈ S, f z ≤ f x := by
  let T (x : S) := {z ∈ S | f x ≤ f z}
  have hcl (x : S) : IsClosed (T x) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    by_cases h : z ∈ S
    · have hl : f z < f x := lt_of_not_ge fun hn => hz ⟨h,hn⟩
      filter_upwards [eventually_nhdsWithin_iff.mp (hu z h _ hl)] with u hu'
      exact fun he => not_le_of_gt (hu' he.1) he.2
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds h] with u hu'
    exact fun he => hu' he.1
  have hd : Directed (· ⊇ ·) T := by
    intro x y
    rcases le_total (f x) (f y) with h|h
    · exact ⟨y,fun _ hz => ⟨hz.1,h.trans hz.2⟩,Subset.rfl⟩
    exact ⟨x,Subset.rfl,fun _ hz => ⟨hz.1,h.trans hz.2⟩⟩
  letI : Nonempty S := hne.to_subtype
  obtain ⟨u,hu'⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hd (fun x => ⟨x,x.2,le_rfl⟩)
    (fun x => hc.of_isClosed_subset (hcl x) (fun _ hz => hz.1)) hcl
  exact ⟨u,(mem_iInter.mp hu' (Classical.arbitrary S)).1,
    fun z hz => (mem_iInter.mp hu' ⟨z,hz⟩).2⟩

/-- A nonnegative upper semicontinuous minorant of an envelope vanishing at
both endpoints attains its supremum in the open interval. -/
theorem open_max {a b : ℝ} (hab : a<b) {f g : ℝ → ℝ}
    (hl : Tendsto g (𝓝[>] a) (𝓝 0)) (hr : Tendsto g (𝓝[<] b) (𝓝 0))
    (hnn : ∀ c ∈ Ioo a b, 0 ≤ f c)
    (hdom : ∀ c ∈ Ioo a b, f c ≤ g c)
    (husc : UpperSemicontinuousOn f (Ioo a b)) :
    ∃ c ∈ Ioo a b, ∀ t ∈ Ioo a b, f t ≤ f c := by
  by_cases hp : ∃ c ∈ Ioo a b, 0<f c
  · obtain ⟨z,hz,hp⟩ := hp
    obtain ⟨u,hu,hU⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hz.1).mp
      (hl.eventually_lt_const hp)
    obtain ⟨v,hv,hV⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hz.2).mp
      (hr.eventually_lt_const hp)
    have hsub : Icc u v ⊆ Ioo a b := fun _ ht =>
      ⟨hu.1.trans_le ht.1,ht.2.trans_lt hv.2⟩
    have hz' : z ∈ Icc u v := ⟨hu.2,hv.1⟩
    obtain ⟨c,hc,hmax⟩ := compact_max isCompact_Icc ⟨z,hz'⟩ (husc.mono hsub)
    refine ⟨c,hsub hc,fun t ht => ?_⟩
    rcases lt_or_ge t u with h|h
    · exact (hdom t ht).trans ((show g t < f z from hU ⟨ht.1,h⟩).le.trans (hmax z hz'))
    rcases lt_or_ge v t with h'|h'
    · exact (hdom t ht).trans ((show g t < f z from hV ⟨h',ht.2⟩).le.trans (hmax z hz'))
    exact hmax t ⟨h,h'⟩
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr hab
  exact ⟨z,hz,fun t ht => (le_of_not_gt (fun h => hp ⟨t,ht,h⟩)).trans (hnn z hz)⟩

variable {n : ℕ} {s : ℝ} {ι : Type*} [Fintype ι]

theorem maximum_usc (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (h m y : ι → ℝ) (f : ℝ → ℝ)
    (hnn : ∀ c ∈ Ioo (-1:ℝ) 1, 0 ≤ f c)
    (hdom : ∀ c ∈ Ioo (-1:ℝ) 1, f c ≤ BCT.game n s h m c y)
    (husc : UpperSemicontinuousOn f (Ioo (-1:ℝ) 1)) :
    ∃ c ∈ Ioo (-1:ℝ) 1, ∀ t ∈ Ioo (-1:ℝ) 1, f t ≤ f c :=
  open_max (by norm_num) (endpoints hn hs h m y).1 (endpoints hn hs h m y).2 hnn hdom husc

theorem maximum (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (h m y : ι → ℝ) (f : ℝ → ℝ)
    (hnn : ∀ c ∈ Ioo (-1:ℝ) 1, 0 ≤ f c)
    (hdom : ∀ c ∈ Ioo (-1:ℝ) 1, f c ≤ BCT.game n s h m c y)
    (husc : ∀ c ∈ Ioo (-1:ℝ) 1, ∃ g : ℝ → ℝ, ContinuousOn g (Ioo (-1:ℝ) 1) ∧
      g c = f c ∧ ∀ t ∈ Ioo (-1:ℝ) 1, f t ≤ g t) :
    ∃ c ∈ Ioo (-1:ℝ) 1, ∀ t ∈ Ioo (-1:ℝ) 1, f t ≤ f c := by
  apply maximum_usc hn hs h m y f hnn hdom
  intro c hc r hr
  obtain ⟨g,hg,he,hg'⟩ := husc c hc
  filter_upwards [self_mem_nhdsWithin,hg.upperSemicontinuousOn c hc r (he.trans_lt hr)]
    with t ht hl
  exact (hg' t ht).trans_lt hl

end Planar.BCE
