import LHForm
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension KL.Plane
variable {A B C P J : Set (Space 2)} {t : ℝ}

open LH

theorem qadd (hA : Body A) (hP : Body P) (hB : Body B) (hC : Body C) (ht : 0≤t) :
    Q B (A+t • P) C=Q B A C+t*Q B P C := by
  simp only [Q,LH.add hA (hP.smul t) hB,LH.add hA (hP.smul t) hC,
    LH.smul hP hB ht,LH.smul hP hC ht]
  ring

theorem flip (A B C : Set (Space 2)) : Q B A C=Q B C A := by
  simp only [Q,LH.symm A C]; ring

theorem qadd' (hA : Body A) (hP : Body P) (hB : Body B) (hC : Body C) (ht : 0≤t) :
    Q B C (A+t • P)=Q B C A+t*Q B C P := by
  rw [flip,qadd hA hP hB hC ht,flip A B C,flip P B C]

theorem along (hA : PR.Solid A) (hB : PR.Solid B) (hP : Body P) (hJ : Body J)
    (ht : 0≤t) : 0 ≤ (Q B P P-2*Q B J P+Q B J J)*(t*t)+
      2*(Q B A P-Q B A J)*t+Q B A A := by
  have h := projected (thick hA (hP.smul t)) hB (thick hB (hJ.smul t))
  have a := body hA
  have b := body hB
  have z (X) : Q B B X = 0 := by rw [Q,diag hB,LH.symm B X]; ring
  simp only [qadd a hP b (a.add (hP.smul t)) ht,qadd a hP b (b.add (hJ.smul t)) ht,
    qadd b hJ b (b.add (hJ.smul t)) ht,qadd' a hP b a ht,qadd' a hP b hP ht,
    qadd' b hJ b a ht,qadd' b hJ b hP ht,qadd' b hJ b b ht,qadd' b hJ b hJ ht,
    flip P B A,flip P B J,flip A B B,flip P B B,flip J B B,z] at h
  linarith only [h]

theorem cauchy (hA : PR.Solid A) (hB : PR.Solid B) (hP : Body P) (hJ : Body J) :
    (Q B A P-Q B A J)^2 ≤ Q B A A*(Q B P P-2*Q B J P+Q B J J) := by
  have hd := discrim_le_zero (a:=Q B P P-2*Q B J P+Q B J J)
    (b:=2*(Q B A P-Q B A J)) (c:=Q B A A) (by
      intro r
      rcases le_total 0 r with hr|hr
      · linarith only [along hA hB hP hJ hr]
      have h := along hA hB hJ hP (neg_nonneg.mpr hr)
      rw [flip P B J] at h
      linarith only [h])
  unfold discrim at hd
  linarith only [hd]

end Planar.OA
