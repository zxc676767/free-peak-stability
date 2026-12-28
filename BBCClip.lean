import BBCTail
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBC
open Dimension ND NP NJ OQ ON
variable {m : ℕ} {A B C D K : Set (Space (m+2))} {k : ℝ}


/-- Two-sided truncation of a virtual direction. The two nonnegative
quantities `M K E C` and `M K W U` are the first mixed coefficients
of its positive and negative excess over `k h_K`, respectively. -/
theorem clip (hk : PR.Solid K) (hz : 0∈K) (ha : PR.Solid A) (hb : PR.Solid B) (ht : 0<k) :
    ∃ C E U V W : Set (Space (m+2)), PR.Solid C ∧ PR.Solid E ∧ PR.Solid U ∧ PR.Solid V ∧
      PR.Solid W ∧
      (∀ p, supVal U p - supVal V p =
        max (min (supVal B p - supVal A p) (k*supVal K p)) (-(k*supVal K p))) ∧
      (∀ p, supVal C p - supVal E p = max (supVal B p - supVal A p - k*supVal K p) 0) ∧
      (∀ p, supVal U p - supVal W p = max (supVal A p - supVal B p - k*supVal K p) 0) ∧
      0 ≤ M K E C ∧ 0 ≤ M K W U ∧
      M K V U = M K A B - M K E C + M K W U ∧
      Q K V U ≤ Q K A B + 2*(k - M K A B + M K E C)*M K E C +
        2*(k + M K A B - M K E C + M K W U)*M K W U := by
  obtain ⟨C,D,E,hc,hd,he,hf,hp,hn,hm,hq⟩ := clip_above hk ha hb ht
  obtain ⟨U,V,W,hu,hv,hw,hf',hp',hn',hm',hq'⟩ := clip_above hk hd hc ht
  have hr : M K D C= -M K C D := by rw [M,M,OQ.linear,OQ.linear];ring
  have hs : M K V U= -M K U V := by rw [M,M,OQ.linear,OQ.linear];ring
  rw [hr,hm] at hq' hm'
  rw [Q_symm K hu hv,Q_symm K hd hc] at hq'
  refine ⟨C,E,U,V,W,hc,he,hu,hv,hw,?_,hp,?_,hn,hn',?_,?_⟩
  · intro p
    rw [←neg_sub (supVal V p),hf',←neg_sub (supVal D p),hf]
    generalize min (supVal B p - supVal A p) (k * supVal K p) = z
    rcases le_total (-z) (k*supVal K p) with h|h
    · rw [min_eq_left h,neg_neg,max_eq_left (by linarith only [h])]
    rw [min_eq_right h,max_eq_right (by linarith only [h])]
  · intro p
    have h₀ := sup_mem hk hz p
    rw [map_zero] at h₀
    have h₁ := mul_nonneg ht.le h₀
    rw [hp',←neg_sub (supVal D p),hf]
    rcases le_total (supVal B p - supVal A p) (k * supVal K p) with h|h
    · rw [min_eq_left h,neg_sub]
    rw [min_eq_right h,max_eq_right (by linarith only [h₁]),
      max_eq_right (by linarith only [h,h₁])]
  · rw [hs,hm']
    ring
  linarith only [hq,hq']

end Planar.BBC