import IGMMin
import IDEDual
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IGM
open Dimension ND NP NJ OP OQ BL HG QC YH IDE
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {s b c : ℝ} {x : Space n} {C D : Set (Dir n)}

variable [Nontrivial (Space n)]

theorem compare (h : Motion K S H d F) (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hC : MeasurableSet C) (hD : MeasurableSet D) (hle : C ≤ᵐ[σ n] D) :
    joint s K F C ≤ joint s K F D ∧
    (joint s K F C = joint s K F D ↔ ∃ b x, fit s K F C b x = joint s K F C ∧
      contactMass (σ n) C (YJ.residual K F b x) = contactMass (σ n) D (YJ.residual K F b x)) := by
  have hh (b x) := comparison hn hs (YJ.residual_int h b x) hC hD
    (mass_le (YJ.residual_int h b x) hle)
  obtain ⟨b,x,hx⟩ := attained h hn hs hD
  have hv : fit s K F C b x ≤ joint s K F D := (hh b x).1.trans_eq hx
  have hd := (joint_le h hn hs hC b x).trans hv
  refine ⟨hd,⟨fun he => ?_,?_⟩⟩
  · have ho := le_antisymm (hv.trans_eq he.symm) (joint_le h hn hs hC b x)
    exact ⟨b,x,ho,(hh b x).2.mp (ho.trans (he.trans hx.symm))⟩
  · rintro ⟨a,y,ha,hy⟩
    exact le_antisymm hd ((joint_le h hn hs hD a y).trans_eq (((hh a y).2.mpr hy).symm.trans ha))

theorem premium_iff (h : Motion K S H d F) (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hC : MeasurableSet C) :
    YJ.joint s K F ≤ joint s K F C ∧
    (YJ.joint s K F = joint s K F C ↔ ∃ b x, YJ.fitScore s K F b x = YJ.joint s K F ∧
      ∀ᵐ ω ∂(σ n).restrict C, 0 ≤ YJ.residual K F b x ω) := by
  obtain ⟨b,x,hx⟩ := attained h hn hs hC
  have hv := (free_le h hn hs hC b x).trans_eq hx
  have hd := (YJ.joint_le h hs b x).trans hv
  have hh (a y) := (free hn hs (YJ.residual_int h a y) hC).2.trans
    (mass_iff (YJ.residual_int h a y))
  refine ⟨hd,⟨fun he => ?_,?_⟩⟩
  · have ho := le_antisymm (hv.trans_eq he.symm) (YJ.joint_le h hs b x)
    exact ⟨b,x,ho,(hh b x).mp (ho.trans (he.trans hx.symm))⟩
  · rintro ⟨a,y,ha,hy⟩
    exact le_antisymm hd ((joint_le h hn hs hC a y).trans_eq (((hh a y).mpr hy).symm.trans ha))

end Planar.IGM