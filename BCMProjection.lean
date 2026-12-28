import BCMBase
noncomputable section
open Set Filter Metric
open scoped Topology Classical
namespace Planar.BCM
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A S T : Set X} {I : Set ℝ} {f : ℝ → X → ℝ} {a b c B : ℝ}


def graph (A : Set X) (f : ℝ → X → ℝ) (B a b : ℝ) (T : Set X) :=
  {p : ℝ × X | p.1∈Icc a b ∧ p.2∈T ∧ p.2∈low A f B p.1}

omit [NormedSpace ℝ X] in
theorem closed_graph (hv : Convex ℝ I) (hk : ∀ c∈I, IsCompact (low A f B c))
    (hc : ∀ x∈A, ContinuousOn (fun c => f c x) I)
    (hq : ∀ x∈A, Convex ℝ {c∈I | B < f c x})
    (ha : a∈I) (hb : b∈I) (ht : IsClosed T) (hs : T ⊆ A) :
    IsClosed (graph A f B a b T) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨c,x⟩ h
  by_cases he : (c,x)∈Icc a b ×ˢ T
  · have hx : x∈A := hs he.2
    have hy : B < f c x := lt_of_not_ge fun hy => h ⟨he.1,he.2,hx,hy⟩
    obtain ⟨u,hu,v,hv',h₁,h₂,δ,hδ,hb'⟩ := bracket hv hc ha hb he.1 hx hy
    let V := (low A f B u ∪ low A f B v)ᶜ
    have ho : IsOpen V := ((hk u hu).isClosed.union (hk v hv').isClosed).isOpen_compl
    have hh : x∈V := by
      rintro (h'|h')
      · exact not_le.mpr h₁ h'.2
      exact not_le.mpr h₂ h'.2
    apply mem_of_superset ((isOpen_ball.prod ho).mem_nhds
      (show (c,x)∈ball c δ ×ˢ V from ⟨mem_ball_self hδ,hh⟩))
    rintro ⟨d,y⟩ ⟨hd,hy'⟩ hp
    exact hy' (interval_cover hq hu hv' (hb' ⟨hd,hp.1⟩) hp.2.2)
  exact mem_of_superset ((isClosed_Icc.prod ht).isOpen_compl.mem_nhds he)
    (fun _ hp h' => hp ⟨h'.1,h'.2.1⟩)

/- The parameter projection is closed on every compact interval. Only
continuity along the parameter and closed individual low sets are used. -/
omit [NormedSpace ℝ X] in
theorem closed_hit (hv : Convex ℝ I) (hk : ∀ c∈I, IsCompact (low A f B c))
    (hc : ∀ x∈A, ContinuousOn (fun c => f c x) I)
    (hq : ∀ x∈A, Convex ℝ {c∈I | B < f c x})
    (ha : a∈I) (hb : b∈I) (ht : IsCompact T) (hs : T ⊆ A) :
    IsClosed (hit A f B a b T) := by
  have hh : IsCompact (graph A f B a b T) :=
    (isCompact_Icc.prod ht).of_isClosed_subset (closed_graph hv hk hc hq ha hb ht.isClosed hs)
      (fun _ hp => ⟨hp.1,hp.2.1⟩)
  have he : hit A f B a b T = Prod.fst '' graph A f B a b T := by
    ext c
    constructor
    · rintro ⟨hj,x,hx,hy⟩
      exact ⟨(c,x),⟨hj,hx,hy⟩,rfl⟩
    rintro ⟨⟨c,x⟩,⟨hj,hx,hy⟩,rfl⟩
    exact ⟨hj,x,hx,hy⟩
  rw [he]
  exact (hh.image continuous_fst).isClosed

end Planar.BCM