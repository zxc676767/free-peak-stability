import YBJoint
import YBTranslate

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YB
open YH YJ
variable {n : ℕ} {s c d z t β : ℝ}

open Dimension ND NP NJ OP OQ QC
variable {K : Set (Space n)} {S H : ℕ → Set (Space n)} {δ : ℕ → ℝ}
  {F : Dir n → ℝ} {u : ℝ} {x : Space n}

/-- At zero intercept the optimal bias is zero, regardless of translation. -/
theorem fit_zero (h : Motion K S H δ F) (hs : 0<1+(n:ℝ)*s)
    (hm : (∫ ω, power K ω*F ω ∂σ n)=0) (x : Space n) :
    fitScore s K F 0 x=QC.cost K F 0 x*price n s 0 := by
  have hd := diff_mass h 0 x
  rw [hm,mul_zero,sub_zero,sub_eq_zero] at hd
  have hp : 0≤posMass K F 0 x := plus_nn _ _
  have hq : 0≤negMass K F 0 x := minus_nn _ _
  rw [fitScore,score_eq h.pos hs hp hq zero_mem
    ((balance_zero h.pos hs).mpr hd),YJ.gain,neg_zero,←add_mul,sum_mass h]

/-- The full binary problem, including all translations. Both inequalities
are strict for unbalanced mass, and the optimal intercept is unique. -/
theorem joint_binary (h : Motion K S H δ F) (hs : 0<1+(n:ℝ)*s)
    (hm : (∫ ω, power K ω*F ω ∂σ n)=0)
    (ht : 1<t) (h₂ : ∀ᵐ ω ∂σ n, F ω=t ∨ F ω= -1)
    (hK : ∀ y∈K, -y∈K) (hF : ∀ᵐ ω ∂σ n, F (-ω)=F ω)
    (hc : c∈Ioo (-1:ℝ) 1) (ho : Opt n s t c β) :
    joint s K F=volume.real K*n*price n s c ∧
      volume.real K*n*price n s 0 < joint s K F ∧
      joint s K F < QC.cost K F 0 0*price n s 0 ∧
      ∀ u x, fitScore s K F u x=joint s K F ↔
        u=β ∧ ∀ᵐ ω ∂σ n, |nu K 0 ω x| ≤ |F ω-u| := by
  obtain ⟨he,hl,hu⟩ := joint_optimal h hs hm ht h₂ hK hF hc ho
  refine ⟨he,hl,?_,fun u x => (hu u x).trans (and_congr_right' (translation_iff h hK hF u x))⟩
  rw [←fit_zero h hs hm]
  have hb := (fit_optimal h hs hm ht h₂ hK hF hc ho 0 0).1
  exact (he.trans_le hb).lt_of_ne (fun hx => ho.range.2.ne' ((hu _ _).mp hx.symm).1)

end Planar.YB
