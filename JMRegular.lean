import JMVersion

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JM
open QP
variable {n : ℕ} {ν : Measure (Vec n)} {p : Vec n → ℝ} {x y : Vec n} {t u : ℝ}

variable [IsProbabilityMeasure ν]

theorem regular (h : Density ν p) : Density ν (reg p) := by
  have he := same h
  have hv := he.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr h.ac)
  have hi : info (reg p) =ᵐ[ν] info p := hv.mono fun x hx => by simp [info,hx]
  have hm : entropy ν (reg p) = entropy ν p := integral_congr_ae hi
  have hc : centered ν (reg p) =ᵐ[ν] centered ν p := hi.mono fun x hx => by simp [centered,hx,hm]
  refine ⟨(usc h).measurable,nn p,shape h,?_,?_,h.finite.congr hi.symm,
    h.second.congr (hc.pow_const 2).symm,h.third.congr (hc.pow_const 3).symm⟩
  · exact h.law.trans (withDensity_congr_ae
      (he.symm.mono fun _ hx => congrArg ENNReal.ofReal hx))
  filter_upwards [hv,h.pos] with x hx hp
  exact hx.symm ▸ hp

theorem representative (h : Density ν p) :
    ∃ q, Density ν q ∧ UpperSemicontinuous q ∧ q =ᵐ[volume] p ∧
      variance ν p = variance ν q ∧ thirdMoment ν p = thirdMoment ν q ∧
      stdLaw ν p = stdLaw ν q :=
  ⟨reg p,regular h,usc h,same h,h.same (regular h)⟩

end Planar.JM
