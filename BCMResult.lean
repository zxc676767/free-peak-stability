import BCMBinary

noncomputable section
open Set Filter Metric
open scoped Topology Classical
namespace Planar.BCM
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A S T : Set X} {I : Set ℝ} {f : ℝ → X → ℝ} {a b c B : ℝ}


theorem finite_inter (hv : Convex ℝ I)
    (hk : ∀ c∈I, IsCompact (low A f B c)) (hx : ∀ c∈I, Convex ℝ (low A f B c))
    (hn : ∀ c∈I, (low A f B c).Nonempty)
    (hc : ∀ x∈A, ContinuousOn (fun c => f c x) I)
    (hq : ∀ x∈A, Convex ℝ {c∈I | B < f c x})
    (u : Finset I) :
    let S := ⋂ c∈u, low A f B c.val
    IsClosed S ∧ Convex ℝ S ∧ ∀ c∈I, (S∩low A f B c).Nonempty := by
  induction u using Finset.induction_on with
  | empty =>
    have he : (⋂ c∈(∅ : Finset I), low A f B c.val) = univ := by ext; simp
    dsimp only
    rw [he]
    simp only [univ_inter]
    exact ⟨isClosed_univ,convex_univ,hn⟩
  | @insert a u _ ih =>
    let S := ⋂ c∈u, low A f B c.val
    have he : (⋂ c∈insert a u, low A f B c.val) = S∩low A f B a.val := by
      ext x
      simp [S,and_comm]
    dsimp only
    rw [he]
    obtain ⟨hs,ht,hu⟩ := ih
    exact ⟨hs.inter (hk _ a.property).isClosed,ht.inter (hx _ a.property),
      fun c h => binary hv hk hx hc hq hs ht hu a.property h⟩

/-- A common sublevel witness for a one-dimensional parameter. Neither
compactness nor convexity of the whole search domain is required. The only
shape condition in the parameter is convexity of the strict upper level
at the chosen threshold. -/
theorem minimax (hi : I.Nonempty) (hv : Convex ℝ I)
    (hk : ∀ c∈I, IsCompact (low A f B c)) (hx : ∀ c∈I, Convex ℝ (low A f B c))
    (hn : ∀ c∈I, (low A f B c).Nonempty)
    (hc : ∀ x∈A, ContinuousOn (fun c => f c x) I)
    (hq : ∀ x∈A, Convex ℝ {c∈I | B < f c x}) :
    ∃ x∈A, ∀ c∈I, f c x≤B := by
  obtain ⟨a,ha⟩ := hi
  let L : I → Set X := fun c => low A f B c.val
  have hf (u : Finset I) : (low A f B a ∩ ⋂ c∈u, L c).Nonempty := by
    rw [inter_comm]
    exact (finite_inter hv hk hx hn hc hq u).2.2 a ha
  obtain ⟨x,h₁,h₂⟩ := (hk a ha).inter_iInter_nonempty L
    (fun c => (hk _ c.property).isClosed) hf
  exact ⟨x,h₁.1,fun c h => (mem_iInter.mp h₂ ⟨c,h⟩).2⟩

theorem minimax_concave (hi : I.Nonempty) (hv : Convex ℝ I)
    (hk : ∀ c∈I, IsCompact (low A f B c)) (hx : ∀ c∈I, Convex ℝ (low A f B c))
    (hn : ∀ c∈I, (low A f B c).Nonempty)
    (hc : ∀ x∈A, ContinuousOn (fun c => f c x) I)
    (hq : ∀ x∈A, ConcaveOn ℝ I (fun c => f c x)) :
    ∃ x∈A, ∀ c∈I, f c x≤B :=
  minimax hi hv hk hx hn hc (fun x h => (hq x h).convex_gt B)

end Planar.BCM