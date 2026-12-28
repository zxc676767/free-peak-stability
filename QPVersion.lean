import QPRealize
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


variable {P : Measure (Vec n)} {p q : Vec n → ℝ}

theorem Density.ac (h : Density P p) : P ≪ volume := by
  rw [h.law]
  exact withDensity_absolutelyContinuous _ _

theorem Density.same (h : Density P p) (g : Density P q) :
    variance P p = variance P q ∧ thirdMoment P p = thirdMoment P q ∧
    stdLaw P p = stdLaw P q := by
  have ha := (withDensity_eq_iff_of_sigmaFinite h.meas.ennreal_ofReal.aemeasurable
    g.meas.ennreal_ofReal.aemeasurable).mp (h.law.symm.trans g.law)
  have hi : info p =ᵐ[P] info q := by
    filter_upwards [ha.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr h.ac)] with x hx
    have he : p x = q x := (ENNReal.ofReal_eq_ofReal_iff (h.nn x) (g.nn x)).mp hx
    simp [info,he]
  have hm : entropy P p = entropy P q := integral_congr_ae hi
  have hc : centered P p =ᵐ[P] centered P q := hi.mono fun x hx => by simp [centered,hx,hm]
  have hv : variance P p = variance P q := integral_congr_ae (hc.pow_const 2)
  refine ⟨hv,integral_congr_ae (hc.pow_const 3),Measure.map_congr ?_⟩
  filter_upwards [hc] with x hx
  simp only [std,hv,hx]

end Planar.QP
