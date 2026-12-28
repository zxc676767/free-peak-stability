import TCBase

/-! A bounded sign test has a centred prefix integral at most H(1-H). -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {f g X w l : ℝ → ℝ} {a c t u x y z C : ℝ} {n : ℕ}

def adjustment (I : Set ℝ) (n : ℕ) (w p : ℝ → ℝ) (t : ℝ) :=
  (∫ u in I, p u) * (T I n w t*w t) - p t

def dualCut (I : Set ℝ) (n : ℕ) (w l p : ℝ → ℝ) (C t : ℝ) :=
  adjustment I n w p t + C * ((l t-referenceMean I n w l)*(T I n w t*w t))

variable {p : ℝ → ℝ}
namespace Model
variable (h : Model I n w l)
include h

theorem adjustment_int (hp : IntegrableOn p I) :
    IntegrableOn (adjustment I n w p) I :=
  (h.T_int.integrable.const_mul _).sub hp

theorem adjustment_zero (hp : IntegrableOn p I) :
    (∫ t in I, adjustment I n w p t) = 0 := by
  have hm : (∫ t in I, T I n w t*w t) = 1 := h.T_mass
  unfold adjustment
  rw [integral_sub (h.T_int.integrable.const_mul _) hp,
    integral_const_mul,hm,mul_one,sub_self]

theorem adjustment_bound (hp : IntegrableOn p I)
    (hb : ∀ t ∈ I, |p t| ≤ (T I n w t*w t)/2) (z : ℝ) :
    (∫ t in Iic z, adjustment I n w p t ∂volume.restrict I) ≤
      headMass I n w z * (1-headMass I n w z) := by
  have hi : ∀ᵐ t ∂volume.restrict I, |p t| ≤ (T I n w t*w t)/2 :=
    (ae_restrict_mem h.dom.isOpen.measurableSet).mono hb
  have hm (s : Set ℝ) :
      |∫ t in s,p t ∂volume.restrict I| ≤
        (∫ t in s,T I n w t*w t ∂volume.restrict I)/2 := by
    rw [← integral_div]
    exact abs_integral_le_integral_abs.trans (integral_mono_ae hp.integrable.abs.integrableOn
      (h.T_int.integrable.div_const 2).integrableOn (ae_restrict_of_ae hi))
  have h₀ := (abs_le.mp (hm (Iic z))).1
  have h₁ := (abs_le.mp (hm (Ioi z))).2
  rw [h.tailMass_eq] at h₁
  obtain ⟨he,he'⟩ := h.headMass_bounds z
  have hh := mul_le_mul_of_nonneg_left h₁ he
  have ht := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr he')
  unfold adjustment
  rw [integral_sub (h.T_int.integrable.integrableOn.integrable.const_mul _)
    hp.integrable.integrableOn,integral_const_mul,← cutsplit hp z]
  unfold headMass at *
  linarith only [hh,ht]

theorem dualCut_int (hp : IntegrableOn p I) (C : ℝ) :
    IntegrableOn (dualCut I n w l p C) I :=
  (h.adjustment_int hp).integrable.add (h.centered_int.integrable.const_mul _)

theorem dualCut_zero (hp : IntegrableOn p I) (C : ℝ) :
    (∫ t in I, dualCut I n w l p C t) = 0 := by
  unfold dualCut
  rw [integral_add (h.adjustment_int hp) (h.centered_int.integrable.const_mul _),
    h.adjustment_zero hp,integral_const_mul,h.centered_zero,mul_zero,add_zero]

theorem dualCut_bound (hp : IntegrableOn p I)
    (hb : ∀ t ∈ I, |p t| ≤ (T I n w t*w t)/2)
    (hc : ∀ z ∈ I, headMass I n w z * (1-headMass I n w z) ≤ C * tailCost I n w l z)
    (hz : z ∈ I) :
    (∫ t in Iic z,dualCut I n w l p C t ∂volume.restrict I) ≤ 0 := by
  have he := (cutsplit h.centered_int z).trans h.centered_zero
  have h₀ := (h.adjustment_bound hp hb z).trans (hc z hz)
  unfold tailCost at h₀
  unfold dualCut
  rw [integral_add (h.adjustment_int hp).integrable.integrableOn
    (h.centered_int.integrable.const_mul _).integrableOn,integral_const_mul]
  linarith only [h₀,congrArg (fun a => C*a) he]

end Model

end Planar.TF

