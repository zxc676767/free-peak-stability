import MTRenyi

/-! With two fixed orders, including for instance Shannon and another
order, a nondegenerate endpoint has exactly one knot and one positive
boundary coefficient. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {R S D w : ℝ → ℝ} {s x y : ℝ} {q : ℕ → ℝ}
  {m n j k : ℕ}


open BP Dimension ND
variable {f : Space n → ℝ} {b : Bool}

def IndexThree (I : Set ℝ) (S : ℝ → ℝ) (b : Bool) :=
  ∃ a ∈ I, ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    ∀ t ∈ I, S t = c * ((if b then d*t else d) + min t a)

theorem Spline.three (hs : Spline I S 3 b) : IndexThree I S b := by
  obtain ⟨α,β,A,u,ha,hb,hA,hS,hidx,htype,_⟩ := hs
  have hcard : A.card = 1 := by split_ifs at hidx <;> omega
  obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨hia,hu⟩ := hA a (Finset.mem_singleton_self _)
  rw [Finset.card_singleton] at hidx
  cases b
  · have h0 : ¬ 0 < β := fun h => Bool.false_ne_true (htype.mpr h)
    have ha' : 0 < α := by
      by_contra he
      norm_num [he,h0] at hidx
    have e := le_antisymm (not_lt.mp h0) hb
    refine ⟨a,hia,u a,α/u a,hu,div_pos ha' hu,?_⟩
    intro t ht
    rw [hS t ht,Finset.sum_singleton,e]
    simp only [Bool.false_eq_true,if_false]
    field_simp
    ring
  have hb' := htype.mp rfl
  have h0 : ¬ 0 < α := by
    intro he
    norm_num [he,hb'] at hidx
  have e := le_antisymm (not_lt.mp h0) ha
  refine ⟨a,hia,u a,β/u a,hu,div_pos hb' hu,?_⟩
  intro t ht
  rw [hS t ht,Finset.sum_singleton,e]
  simp only [if_true]
  field_simp
  ring

theorem IndexThree.spline (h : IndexThree I S b) : Spline I S 3 b := by
  obtain ⟨a,ha,c,d,hc,hd,hS⟩ := h
  have hp := mul_pos hc hd
  have hA : ∀ x ∈ ({a} : Finset ℝ), x ∈ I ∧ 0 < c := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact ⟨ha,hc⟩
  cases b
  · refine ⟨c*d,0,{a},fun _ => c,hp.le,le_rfl,hA,?_,by norm_num [hp],by simp,by decide⟩
    intro t ht
    rw [hS t ht,Finset.sum_singleton]
    simp [mul_add]
  refine ⟨0,c*d,{a},fun _ => c,le_rfl,hp.le,hA,?_,by norm_num [hp],by simp [hp],by decide⟩
  intro t ht
  rw [hS t ht,Finset.sum_singleton]
  simp [mul_add,mul_assoc]

theorem two_orders (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : Orders n s q 3)
    (hne : ∃ g ∈ family s f q 2, ¬ EqOn (radius s g) (radius s f) (interval s)) :
    ∃ u ∈ family s f q 2, ∃ v ∈ family s f q 2,
      IndexThree (interval s) (radius s u) false ∧
      IndexThree (interval s) (radius s v) true ∧
      ¬ EqOn (radius s u) (radius s v) (interval s) ∧
      ∀ p, Orders n s p 3 → (∀ i < 2, p i = q i) → ExactOrders s f p 2 u v := by
  obtain ⟨u,hu,v,hv,hpair,horders⟩ := renyi (k:=2) hf hn hs hq
  rcases hpair with ⟨_,_,he⟩ | ⟨hu',hv',huv⟩
  · obtain ⟨g,hg,hh⟩ := hne
    have hc : f ∈ family s f q 2 := ⟨hf,rfl,fun _ _ => rfl⟩
    exact (hh ((he g hg).trans (he f hc).symm)).elim
  exact ⟨u,hu,v,hv,hu'.three,hv'.three,huv,horders⟩

end Planar.MT
