import BCMProjection
noncomputable section
open Set Filter Metric
open scoped Topology Classical
namespace Planar.BCM
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A S T : Set X} {I : Set ℝ} {f : ℝ → X → ℝ} {a b c B : ℝ}


/-- Connectedness of the parameter interval first yields an intermediate
level meeting both endpoint cells. Connectedness in the spatial variable
then gives a single witness in both cells. -/
theorem binary_le (hv : Convex ℝ I)
    (hk : ∀ c∈I, IsCompact (low A f B c)) (hx : ∀ c∈I, Convex ℝ (low A f B c))
    (hc : ∀ x∈A, ContinuousOn (fun c => f c x) I)
    (hq : ∀ x∈A, Convex ℝ {c∈I | B < f c x})
    (hs : IsClosed S) (ht : Convex ℝ S) (hn : ∀ c∈I, (S∩low A f B c).Nonempty)
    (ha : a∈I) (hb : b∈I) (hab : a≤b) :
    ((S∩low A f B a)∩low A f B b).Nonempty := by
  let U := S∩low A f B a
  let V := S∩low A f B b
  let H := hit A f B a b
  have hu : IsClosed (H U) :=
    closed_hit hv hk hc hq ha hb ((hk a ha).inter_left hs) (fun _ h => h.2.1)
  have hw : IsClosed (H V) :=
    closed_hit hv hk hc hq ha hb ((hk b hb).inter_left hs) (fun _ h => h.2.1)
  have hu' : (Icc a b ∩ H U).Nonempty := by
    obtain ⟨x,h₁,h₂⟩ := hn a ha
    exact ⟨a,left_mem_Icc.mpr hab,left_mem_Icc.mpr hab,x,⟨h₁,h₂⟩,h₂⟩
  have hw' : (Icc a b ∩ H V).Nonempty := by
    obtain ⟨x,h₁,h₂⟩ := hn b hb
    exact ⟨b,right_mem_Icc.mpr hab,right_mem_Icc.mpr hab,x,⟨h₁,h₂⟩,h₂⟩
  have hcov : Icc a b ⊆ H U ∪ H V := by
    intro d hd
    obtain ⟨x,h₁,h₂⟩ := hn d (hv.ordConnected.out ha hb hd)
    rcases interval_cover hq ha hb hd h₂ with h|h
    · exact Or.inl ⟨hd,x,⟨h₁,h⟩,h₂⟩
    exact Or.inr ⟨hd,x,⟨h₁,h⟩,h₂⟩
  obtain ⟨d,hd,⟨_,y,hy,hy'⟩,⟨_,z,hz,hz'⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc _ _ hu hw hcov hu' hw'
  have hh := (ht.inter (hx d (hv.ordConnected.out ha hb hd))).isPreconnected
  obtain ⟨x,⟨hs',_⟩,h₁,h₂⟩ := isPreconnected_closed_iff.mp hh _ _
    (hk a ha).isClosed (hk b hb).isClosed (fun _ h => interval_cover hq ha hb hd h.2)
    ⟨y,⟨hy.1,hy'⟩,hy.2⟩ ⟨z,⟨hz.1,hz'⟩,hz.2⟩
  exact ⟨x,⟨hs',h₁⟩,h₂⟩

theorem binary (hv : Convex ℝ I)
    (hk : ∀ c∈I, IsCompact (low A f B c)) (hx : ∀ c∈I, Convex ℝ (low A f B c))
    (hc : ∀ x∈A, ContinuousOn (fun c => f c x) I)
    (hq : ∀ x∈A, Convex ℝ {c∈I | B < f c x})
    (hs : IsClosed S) (ht : Convex ℝ S) (hn : ∀ c∈I, (S∩low A f B c).Nonempty)
    (ha : a∈I) (hb : b∈I) :
    ((S∩low A f B a)∩low A f B b).Nonempty := by
  rcases le_total a b with h|h
  · exact binary_le hv hk hx hc hq hs ht hn ha hb h
  obtain ⟨x,⟨hs',hb'⟩,ha'⟩ := binary_le hv hk hx hc hq hs ht hn hb ha h
  exact ⟨x,⟨hs',ha'⟩,hb'⟩

end Planar.BCM