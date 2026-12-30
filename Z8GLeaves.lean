import Z8GEndpoint

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8G
set_option maxHeartbeats 1600000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ} {p q a b c r h u v C k m t y L : ℝ}

local notation "I" => Ioi (0:ℝ)

open Z8D QC
variable {x X T j J l K B d : ℝ}

/-- Common rational enclosures for a terminal box. The CDF enclosure,
logarithm enclosure and square-root inequalities are explicit obligations. -/
structure Frame (x X l K T B d : ℝ) : Prop where
  k₀ : 0 ≤ l
  logLo : x ≤ T
  logHi : T ≤ -Real.log (1-x)
  capNN : 0 ≤ B
  capSq : max (x^2+(1-x)^2) (X^2+(1-X)^2) ≤ B^2
  scalePos : 0 < d
  scaleLo : d ≤ stretch K

theorem Frame.cap (f : Frame x X l K T B d) (hp : p ∈ Icc x X) (he : p+q=1)
    (hc : C^2 ≤ p^2+q^2) : C ≤ B := by
  apply le_of_sq_le_sq _ f.capNN
  rw [show q=1-p by linarith] at hc
  exact hc.trans ((cap_mono hp.1 hp.2).trans f.capSq)

def posLeaf (x X l K : ℝ) : Prop :=
  ∃ T B d v s F : ℝ, Frame x X l K T B d ∧ posLimit x T v ∧
    0 ≤ s ∧ s ≤ stretch l ∧ F ≤ Phi (l+v*s) ∧
    min 1 (X+B*K/d)-F < bound l

def negLeaf (x X l K j J : ℝ) : Prop :=
  ∃ T B d v : ℝ, Frame x X l K T B d ∧ negLimit x T v ∧
    (v < j ∨ ∃ R s F : ℝ,
      (R=B ∨ (0 < j ∧ R=min B ((1-x)*max 0 (1-T)/j))) ∧
      stretch K ≤ s ∧ F ≤ Phi (l-min J v*s) ∧
      min 1 (X+R*K/d)-F < bound l)

theorem posLeaf.sound (f : posLeaf x X l K) (hp : p ∈ Icc x X) (hk : k ∈ Icc l K)
    (h : positive p q C y k) : p+C*k/stretch k - Phi (k+y*stretch k) < bound k := by
  obtain ⟨T,B,d,v,s,F,hf,hv,hs,hs',hF,ht⟩ := f
  have hy := yLimit h hp.1 hf.logHi hv
  obtain ⟨_,_,he,hC,hc,hk',h₁,_⟩ := h
  exact box_bound hC.le hp.2 (hf.cap hp he hc) hk'.1 hk.1 hk.2 hf.scalePos hf.scaleLo
    (pos_argument hf.k₀ hk.1 hv.1 hy hs hs') hF h₁ ht

theorem negLeaf.sound (f : negLeaf x X l K j J) (hp : p ∈ Icc x X) (hk : k ∈ Icc l K)
    (hu : u ∈ Icc j J) (h : negative p q C u k) :
    p+C*k/stretch k - Phi (k+(-u)*stretch k) < bound k := by
  obtain ⟨T,B,d,v,hf,hv,ht⟩ := f
  have hu' := uLimit h hp.1 hf.logLo hf.logHi hv
  obtain ⟨_,_,hq,he,hC,hc,hk',h₁,hu₀,hL,hm,_⟩ := h
  rcases ht with hj|⟨R,s,F,hR,hs,hF,h₂⟩
  · exact (hj.not_le (hu.1.trans hu')).elim
  have hc' : C ≤ R := by
    rcases hR with hh|⟨hj,hh⟩
    · exact (hf.cap hp he hc).trans_eq hh.symm
    rw [hh]
    refine le_min (hf.cap hp he hc) ?_
    have hh' := logOrder hq he hp.1 hf.logHi
    have hq' : q=1-p := by linarith
    rw [hq'] at hm hL hh'
    exact low_q (by linarith) hp.1 hL hh' hj hu.1 hC.le hm
  exact box_bound hC.le hp.2 hc' hk'.1 hk.1 hk.2 hf.scalePos hf.scaleLo
    (neg_argument hk'.1 hk.1 hk.2 hs hu₀.1.le (le_min hu.2 hu')) hF h₁ h₂

end Planar.Z8G
