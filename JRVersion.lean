import JMVersion

/-! Upper semicontinuous representatives of nonnegative log-concave
functions. The proof works directly with the closed hypograph of log p.
There is no probability law or global integrability hypothesis. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JR
open QP
open JM (S hyp fiber reg nn pos_iff log_eq cover projected downward)
variable {n : ℕ} {p : Vec n → ℝ} {x : Vec n} {t : ℝ}

theorem cv (h : ConcaveOn ℝ (S p) (fun x => Real.log (p x))) :
    Convex ℝ (hyp p) := h.convex_hypograph.closure

theorem inside (h : ConcaveOn ℝ (S p) (fun x => Real.log (p x)))
    (hx : x ∈ interior (S p)) (ht : t ∈ fiber p x) :
    t ≤ Real.log (p x) := by
  have hc : ContinuousAt (fun y => Real.log (p y)) x :=
    h.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff_seq_limit.mp (show (x,t) ∈ hyp p from ht)
  rw [nhds_prod_eq] at hw'
  exact le_of_tendsto_of_tendsto hw'.snd (hc.tendsto.comp hw'.fst)
    (Eventually.of_forall fun i => (hw i).2)

variable (h : ConcaveOn ℝ (S p) (fun x => Real.log (p x))) (hi : (interior (S p)).Nonempty)
include h hi

theorem bounded (x : Vec n) : BddAbove (fiber p x) := by
  obtain ⟨y,hy⟩ := hi
  let m := (1/2:ℝ) • y + (1/2:ℝ) • x
  refine ⟨2*Real.log (p m)-Real.log (p y),fun t ht => ?_⟩
  have hm : m ∈ interior (S p) := h.1.combo_interior_closure_mem_interior
    hy (projected ht) (by norm_num) (by norm_num) (by norm_num)
  have hc : (1/2:ℝ)*Real.log (p y)+(1/2:ℝ)*t ∈ fiber p m :=
    cv h (show (y,Real.log (p y)) ∈ hyp p from cover (interior_subset hy))
      (show (x,t) ∈ hyp p from ht) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  linarith only [inside h hm hc]

theorem attained (hx : 0 < reg p x) :
    Real.log (reg p x) ∈ fiber p x := by
  rw [log_eq (pos_iff.mp hx)]
  have hc : IsClosed (fiber p x) :=
    (isClosed_closure (s:={z : Vec n × ℝ | z.1 ∈ S p ∧ z.2 ≤ Real.log (p z.1)})).preimage
      (show Continuous (fun u : ℝ => (x,u)) by fun_prop)
  exact hc.csSup_mem (pos_iff.mp hx) (bounded h hi x)

theorem le_iff (ht : 0 < t) :
    t ≤ reg p x ↔ Real.log t ∈ fiber p x := by
  constructor
  · intro hx
    exact downward (attained h hi (ht.trans_le hx)) (Real.log_le_log ht hx)
  intro hv
  have hy := pos_iff.mpr (show (fiber p x).Nonempty from ⟨_,hv⟩)
  rw [← Real.log_le_log_iff ht hy,log_eq (pos_iff.mp hy)]
  exact le_csSup (bounded h hi x) hv

theorem usc : UpperSemicontinuous (reg p) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro y
  rcases le_or_gt y 0 with hy|hy
  · rw [show reg p ⁻¹' Ici y = univ from eq_univ_of_forall fun x => hy.trans (nn p x)]
    exact isClosed_univ
  rw [show reg p ⁻¹' Ici y = (fun x => (x,Real.log y)) ⁻¹' hyp p from
    Set.ext fun _ => le_iff h hi hy]
  exact isClosed_closure.preimage (by fun_prop)

theorem shape : ConcaveOn ℝ {x | 0 < reg p x} (fun x => Real.log (reg p x)) := by
  apply concaveOn_of_convex_hypograph
  convert cv h using 1
  ext ⟨x,t⟩
  change (0 < reg p x ∧ t ≤ Real.log (reg p x)) ↔ t ∈ fiber p x
  constructor
  · exact fun hx => downward (attained h hi hx.1) hx.2
  intro hx
  have hx' : (fiber p x).Nonempty := ⟨_,hx⟩
  exact ⟨pos_iff.mpr hx',by rw [log_eq hx'];exact le_csSup (bounded h hi x) hx⟩

theorem on_interior : EqOn (reg p) p (interior (S p)) := by
  intro x hx
  have hp : 0 < p x := show x ∈ S p from interior_subset hx
  have hg := (le_iff h hi hp).mpr (cover hp)
  exact le_antisymm ((Real.log_le_log_iff (hp.trans_le hg) hp).mp
    (inside h hx (attained h hi (hp.trans_le hg)))) hg

theorem same (hnn : ∀ x, 0 ≤ p x) : reg p =ᵐ[volume] p := by
  have he : ∀ᵐ x ∂volume, x ∉ frontier (S p) := by
    simp only [ae_iff,not_not,setOf_mem_eq]
    exact h.1.addHaar_frontier volume
  filter_upwards [he] with x hx
  by_cases hh : x ∈ closure (S p)
  · exact on_interior h hi (by by_contra hn;exact hx ⟨hh,hn⟩)
  have hz : p x = 0 := le_antisymm (not_lt.mp fun hg => hh (subset_closure hg)) (hnn x)
  rw [hz,reg,if_neg]
  exact fun ⟨_,ht⟩ => hh (projected ht)

omit h hi in
theorem version (h : ConcaveOn ℝ {x : QP.Vec n | 0 < p x} (fun x => Real.log (p x)))
    (hnn : ∀ x, 0 ≤ p x) (hi : (interior {x | 0 < p x}).Nonempty) :
    ∃ q : QP.Vec n → ℝ, UpperSemicontinuous q ∧ (∀ x, 0 ≤ q x) ∧
      ConcaveOn ℝ {x | 0 < q x} (fun x => Real.log (q x)) ∧ q =ᵐ[volume] p :=
  ⟨reg p,usc h hi,nn p,shape h hi,same h hi hnn⟩

end Planar.JR
