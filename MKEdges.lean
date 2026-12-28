import MKProject

/-! Distinct zero counts survive compactification, including zeros at both endpoints. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

theorem kernel_distinct (hd : Dom I) (hg : ContinuousOn g I)
    (hi : IntegrableOn (fun t => (1+t)*|g t|) I) (hz : Zeros I g k)
    (ha : 0 < α → (∫ t in I, g t) = 0) (hb : 0 < β → (∫ t in I, g t*t) = 0)
    (A : Finset ℝ) (hA : InnerNodes I (H I g) A) :
    A.card + (if 0 < α then 1 else 0) + (if 0 < β then 1 else 0) ≤ k := by
  obtain ⟨h₀,h₁⟩ := H_regular hd hg hi
  obtain ⟨B,hB,hB',_⟩ := first_gaps hd h₀ (H_origin hd g) (β:=β)
    (fun h => H_end hd hg hi (hb h)) A hA
  obtain ⟨C,hC,hC'⟩ := prepend_zero hd (α:=α)
    (fun h => (H₁_origin hd g).trans (ha h)) B hB'
  obtain ⟨D,hD,hD',_⟩ := h₁.through_end hd (H₁_end hd hg hi) C hC'
  have he := hz D fun x hx => ⟨(hD' _ hx).1,neg_eq_zero.mp (hD' _ hx).2⟩
  omega

theorem erase_count (A : Finset ℝ) (x : ℝ) :
    (A.erase x).card + (if 0 < (if x ∈ A then 1 else 0 : ℝ) then 1 else 0) = A.card := by
  by_cases hx : x ∈ A
  · simpa [hx] using Finset.card_erase_add_one hx
  · simp [hx,Finset.erase_eq_of_not_mem hx]

theorem transform_zeros (hd : Dom I) (hg : ContinuousOn g I)
    (hi : IntegrableOn (fun t => (1+t)*|g t|) I) (hz : Zeros I g k) :
    Zeros (Icc 0 (lastPoint I)) (transform I g) k := by
  intro A hA
  let B := (A.erase (lastPoint I)).erase 0
  let α : ℝ := if (0:ℝ) ∈ A.erase (lastPoint I) then 1 else 0
  let β : ℝ := if lastPoint I ∈ A then 1 else 0
  have hB (x) (hx : x ∈ B) : x ∈ Ioo 0 (lastPoint I) ∧ transform I g x = 0 := by
    obtain ⟨h₀,h⟩ := Finset.mem_erase.mp hx
    obtain ⟨h₁,h'⟩ := Finset.mem_erase.mp h
    obtain ⟨hx',e⟩ := hA _ h'
    exact ⟨⟨lt_of_le_of_ne hx'.1 h₀.symm,lt_of_le_of_ne hx'.2 h₁⟩,e⟩
  have ha : 0 < α → (∫ t in I, g t) = 0 := by
    intro h
    have h₀ : (0:ℝ) ∈ A.erase (lastPoint I) := by_contra fun hn => by simp [α,hn] at h
    rw [← transform_zero hd]
    exact (hA _ (Finset.mem_erase.mp h₀).2).2
  have hb : 0 < β → (∫ t in I, g t*t) = 0 := by
    intro h
    have h₀ : lastPoint I ∈ A := by_contra fun hn => by simp [β,hn] at h
    have e := (hA _ h₀).2
    rw [transform_last hd] at e
    exact (div_eq_zero_iff.mp e).resolve_right (last_pos hd).ne'
  have hU : InnerNodes I (H I g) (B.image unsquash) := by
    intro _ hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hx',e⟩ := hB x hx
    rw [transform_mid hd _ hx'] at e
    exact ⟨unsquash_mem hd hx',(div_eq_zero_iff.mp e).resolve_right hx'.1.ne'⟩
  have hc : (B.image unsquash).card = B.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have h := congrArg squash he
    rwa [squash_unsquash ((hB _ hx).1.2.trans_le (last_le_one hd)),
      squash_unsquash ((hB _ hy).1.2.trans_le (last_le_one hd))] at h
  have he := kernel_distinct hd hg hi hz ha hb _ hU
  unfold α β at he
  rw [hc] at he
  unfold B at he
  rw [erase_count,erase_count] at he
  exact he

end Planar.MT

