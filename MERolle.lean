import MTOrders

/-! Zero counting by Rolle's theorem on arbitrary finite sets. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {R S D w : ℝ → ℝ} {s x y : ℝ} {q : ℕ → ℝ}
  {m n j k : ℕ}

theorem rolle_bound (hf : ∀ x, HasDerivAt R (D x) x)
    (hd : Zeros univ D k) : Zeros univ R (k+1) := by
  intro A ha
  have hc : Continuous R := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have h (x y : ℝ) : ∃ t, x ∈ A → y ∈ A → x < y → t ∈ Ioo x y ∧ D t = 0 := by
    by_cases h' : x ∈ A ∧ y ∈ A ∧ x < y
    · obtain ⟨hx,hy,hxy⟩ := h'
      obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_zero hxy hc.continuousOn
        ((ha _ hx).2.trans (ha _ hy).2.symm) (fun t _ => hf t)
      exact ⟨t,fun _ _ _ => ⟨ht,he⟩⟩
    exact ⟨0,fun hx hy hxy => (h' ⟨hx,hy,hxy⟩).elim⟩
  choose t ht using h
  let B := ((A ×ˢ A).filter (fun p => p.1 < p.2)).image (fun p => t p.1 p.2)
  have hb : B.card ≤ k := by
    apply hd
    intro z hz
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hm,hxy⟩ := Finset.mem_filter.mp hm
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
    exact ⟨mem_univ _,(ht x y hx hy hxy).2⟩
  apply le_trans _ (Nat.add_le_add_right ((Finset.card_mono
    (show B \ A ⊆ B from Finset.sdiff_subset)).trans hb) 1)
  apply Finset.card_le_diff_of_interleaved
  intro x hx y hy hxy _
  exact ⟨t x y,Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩,rfl⟩,(ht x y hx hy hxy).1⟩

theorem Zeros.raise (h : Zeros I R m) (hm : m ≤ k) : Zeros I R k :=
  fun A ha => (h A ha).trans hm

theorem Zeros.substitute (h : Zeros univ R k)
    (hi : Set.InjOn D I) (hf : ∀ t ∈ I, S t = 0 → R (D t) = 0) : Zeros I S k := by
  intro A ha
  have he : Set.InjOn D (↑A : Set ℝ) := hi.mono (fun x hx => (ha x hx).1)
  rw [← Finset.card_image_iff.mpr he]
  apply h
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  exact ⟨mem_univ _,hf x (ha x hx).1 (ha x hx).2⟩

end Planar.MT
