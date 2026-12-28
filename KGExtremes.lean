import KGArea

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KG
variable {A B : Set E} {a b t u v x y z r : ℝ}

private theorem compact_interval {S : Set ℝ} (h : IsCompact S) (hc : Convex ℝ S)
    (hne : S.Nonempty) : ∃ a b, a≤b ∧ S=Icc a b := by
  obtain ⟨a,ha⟩ := h.exists_isLeast hne
  obtain ⟨b,hb⟩ := h.exists_isGreatest hne
  exact ⟨a,b,ha.2 hb.1,Subset.antisymm
    (fun x hx => ⟨ha.2 hx,hb.2 hx⟩) (hc.ordConnected.out ha.1 hb.1)⟩

theorem horizontal (ha : IsCompact A) (hc : Convex ℝ A) (hv : 0<volume.real A) :
    ∃ a r, 0<r ∧ Prod.fst '' A = Icc a (a+r) := by
  have hne : A.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,measureReal_empty] at hv
    exact (lt_irrefl _) hv
  have hx : Convex ℝ (Prod.fst '' A) := hc.linear_image (LinearMap.fst ℝ ℝ ℝ)
  obtain ⟨a,b,hab,he⟩ := compact_interval (ha.image continuous_fst) hx (hne.image _)
  refine ⟨a,b-a,sub_pos.mpr (hab.lt_of_ne ?_),by rw [add_sub_cancel,he]⟩
  intro hh
  subst b
  rw [Icc_self] at he
  have hs : A ⊆ ({a} : Set ℝ) ×ˢ (univ : Set ℝ) := by
    intro p hp
    exact ⟨he ▸ (mem_image_of_mem Prod.fst hp),mem_univ _⟩
  have hz : volume A = 0 := by
    apply measure_mono_null hs
    rw [Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]
  rw [Measure.real_def,hz,ENNReal.toReal_zero] at hv
  exact (lt_irrefl _) hv

theorem vertical (ha : IsCompact A) (hc : Convex ℝ A)
    (hx : x∈Prod.fst '' A) :
    ∃ l u : ℝ, l ≤ u ∧ ∀ y : ℝ, (x,y) ∈ A ↔ y ∈ Icc l u := by
  let S := A ∩ {p | p.1=x}
  have hs : IsCompact S := ha.inter_right (isClosed_eq continuous_fst continuous_const)
  have hne : S.Nonempty := by
    obtain ⟨p,hp,hpx⟩ := hx
    exact ⟨p,hp,hpx⟩
  have hv : Convex ℝ S := by
    rintro p ⟨hp,hpx⟩ q ⟨hq,hqx⟩ α β hα hβ h
    refine ⟨hc hp hq hα hβ h,?_⟩
    change α*p.1+β*q.1=x
    rw [show p.1=x from hpx,show q.1=x from hqx,← add_mul,h,one_mul]
  have hy : Convex ℝ (Prod.snd '' S) := hv.linear_image (LinearMap.snd ℝ ℝ ℝ)
  obtain ⟨l,u,hu,he⟩ := compact_interval (hs.image continuous_snd) hy (hne.image _)
  refine ⟨l,u,hu,?_⟩
  intro y
  rw [← he]
  constructor
  · intro h
    exact ⟨(x,y),⟨h,rfl⟩,rfl⟩
  rintro ⟨⟨a,b⟩,⟨hp,hx⟩,hy⟩
  change a=x at hx
  change b=y at hy
  subst a b
  exact hp

end Planar.KG
