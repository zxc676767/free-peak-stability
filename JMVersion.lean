import JMClosure

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JM
open QP
variable {n : ℕ} {ν : Measure (Vec n)} {p : Vec n → ℝ} {x y : Vec n} {t u : ℝ}

def reg (p : Vec n → ℝ) (x : Vec n) :=
  if (fiber p x).Nonempty then Real.exp (sSup (fiber p x)) else 0

theorem nn (p : Vec n → ℝ) (x) : 0 ≤ reg p x := by
  rw [reg]
  split <;> positivity

theorem pos_iff : 0 < reg p x ↔ (fiber p x).Nonempty := by
  by_cases h : (fiber p x).Nonempty <;> simp [reg,h,Real.exp_pos]

theorem log_eq (hx : (fiber p x).Nonempty) : Real.log (reg p x) = sSup (fiber p x) := by
  rw [reg,if_pos hx,Real.log_exp]

variable [IsProbabilityMeasure ν]

theorem attained (h : Density ν p) (hx : 0 < reg p x) :
    Real.log (reg p x) ∈ fiber p x := by
  rw [log_eq (pos_iff.mp hx)]
  have hc : IsClosed (fiber p x) :=
    (isClosed_closure (s:={z : Vec n × ℝ | z.1 ∈ S p ∧ z.2 ≤ Real.log (p z.1)})).preimage
      (show Continuous (fun u : ℝ => (x,u)) by fun_prop)
  exact hc.csSup_mem (pos_iff.mp hx) (bounded h x)

theorem le_iff (h : Density ν p) (ht : 0 < t) :
    t ≤ reg p x ↔ Real.log t ∈ fiber p x := by
  constructor
  · intro hx
    exact downward (attained h (ht.trans_le hx)) (Real.log_le_log ht hx)
  intro hv
  have hy := pos_iff.mpr (show (fiber p x).Nonempty from ⟨_,hv⟩)
  rw [← Real.log_le_log_iff ht hy,log_eq (pos_iff.mp hy)]
  exact le_csSup (bounded h x) hv

theorem usc (h : Density ν p) : UpperSemicontinuous (reg p) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro y
  rcases le_or_gt y 0 with hy|hy
  · rw [show reg p ⁻¹' Ici y = univ from eq_univ_of_forall fun x => hy.trans (nn p x)]
    exact isClosed_univ
  rw [show reg p ⁻¹' Ici y = (fun x => (x,Real.log y)) ⁻¹' hyp p from
    Set.ext fun _ => le_iff h hy]
  exact isClosed_closure.preimage (by fun_prop)

theorem shape (h : Density ν p) :
    ConcaveOn ℝ {x | 0 < reg p x} (fun x => Real.log (reg p x)) := by
  apply concaveOn_of_convex_hypograph
  convert cv h using 1
  ext ⟨x,t⟩
  change (0 < reg p x ∧ t ≤ Real.log (reg p x)) ↔ t ∈ fiber p x
  constructor
  · exact fun hx => downward (attained h hx.1) hx.2
  intro hx
  have hi : (fiber p x).Nonempty := ⟨_,hx⟩
  exact ⟨pos_iff.mpr hi,by rw [log_eq hi];exact le_csSup (bounded h x) hx⟩

theorem same (h : Density ν p) : reg p =ᵐ[volume] p := by
  have he : ∀ᵐ x ∂volume, x ∉ frontier (S p) := by
    simp only [ae_iff,not_not,setOf_mem_eq]
    exact h.shape.1.addHaar_frontier volume
  filter_upwards [he] with x hx
  by_cases hh : x ∈ closure (S p)
  · have hi : x ∈ interior (S p) := by by_contra hn;exact hx ⟨hh,hn⟩
    have hp : 0 < p x := show x ∈ S p from interior_subset hi
    have hg := (le_iff h hp).mpr (cover hp)
    exact le_antisymm ((Real.log_le_log_iff (hp.trans_le hg) hp).mp
      (inside h hi (attained h (hp.trans_le hg)))) hg
  have hz : p x = 0 := le_antisymm (not_lt.mp fun hg => hh (subset_closure hg)) (h.nn x)
  rw [hz,reg,if_neg]
  exact fun ⟨_,ht⟩ => hh (projected ht)

end Planar.JM
