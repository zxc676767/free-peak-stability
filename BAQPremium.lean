import BAQScalar
import BAQStrict

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension ND NP NJ YH ICZ
variable {n : ℕ} {s t c M P Q Z : ℝ}


open QC ICW
variable {K : Set (Space n)} {F : Dir n → ℝ} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {p : Space n}

def extremeMass (n : ℕ) (s P Q Z : ℝ) :=
  P+(Q+Z)=0 ∨ Q=0 ∧ factorAt n s ((Q+Z)/(P+(Q+Z)))=factor n s

theorem fit_bound (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (h : QC.Motion K S H d F) (p : Space n) (b : ℝ) (x : Space n) :
    let C := supportMask K p
    let R := YJ.residual K F b x
    IGM.fit s K F C b x ≤ YJ.fitScore s K F b x * factor n s ∧
    (IGM.fit s K F C b x = YJ.fitScore s K F b x * factor n s ↔
      extremeMass n s (YJ.plus (σ n) R) (YJ.minus ((σ n).restrict Cᶜ) R)
        (YJ.minus ((σ n).restrict C) R)) := by
  intro C R
  have hc := (mask_compact h.interior h.body p).measurableSet
  have ht := scalar hn hs (YJ.plus_nn (σ n) R)
    (YJ.minus_nn ((σ n).restrict Cᶜ) R) (YJ.minus_nn ((σ n).restrict C) R)
  unfold extremeMass
  unfold IGM.fit IDE.value YJ.fitScore YJ.posMass YJ.negMass
  rw [← IDE.split (YJ.residual_int h b x) hc]
  exact ht

theorem peak_bound [Nontrivial (Space n)] (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (h : QC.Motion K S H d F) (p : Space n) :
    IGM.peak s K F p ≤ YJ.joint s K F * factor n s := by
  obtain ⟨b,x,hx⟩ := YJ.attained h hs
  rw [← hx]
  exact (IGM.joint_le h hn hs (mask_compact h.interior h.body p).measurableSet b x).trans
    (fit_bound hn hs h p b x).1

/-- Equality for the comparison of angular optimization problems also
requires a common minimizer. It does not assert geometric attainability. -/
theorem peak_eq_iff [Nontrivial (Space n)] (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (h : QC.Motion K S H d F) (p : Space n) :
    IGM.peak s K F p = YJ.joint s K F * factor n s ↔
      ∃ b x, YJ.fitScore s K F b x = YJ.joint s K F ∧
        IGM.fit s K F (supportMask K p) b x = IGM.peak s K F p ∧
        let C := supportMask K p
        let R := YJ.residual K F b x
        extremeMass n s (YJ.plus (σ n) R) (YJ.minus ((σ n).restrict Cᶜ) R)
          (YJ.minus ((σ n).restrict C) R) := by
  constructor
  · intro he
    obtain ⟨b,x,hx⟩ := YJ.attained h hs
    have hh : IGM.peak s K F p ≤ IGM.fit s K F (supportMask K p) b x :=
      IGM.joint_le h hn hs (mask_compact h.interior h.body p).measurableSet b x
    have hi := (fit_bound hn hs h p b x).1
    rw [hx,← he] at hi
    have hf := le_antisymm hi hh
    exact ⟨b,x,hx,hf,(fit_bound hn hs h p b x).2.mp (by rw [hf,hx,he])⟩
  rintro ⟨b,x,hx,hf,hh⟩
  rw [← hf,← hx]
  exact (fit_bound hn hs h p b x).2.mpr hh

end Planar.BAQ
