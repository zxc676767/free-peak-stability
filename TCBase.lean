import TUPaper
import TFPolar

/-! Centre the reference density at its weighted mean and split it at a real cut. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {f g X w l : ℝ → ℝ} {a c t u x y z C : ℝ} {n : ℕ}

def headMass (I : Set ℝ) (n : ℕ) (w : ℝ → ℝ) (z : ℝ) :=
  ∫ t in Iic z, T I n w t*w t ∂volume.restrict I

def tailCost (I : Set ℝ) (n : ℕ) (w l : ℝ → ℝ) (z : ℝ) :=
  ∫ t in Ioi z, (l t-referenceMean I n w l) * (T I n w t*w t) ∂volume.restrict I

def cutRatio (I : Set ℝ) (n : ℕ) (w l : ℝ → ℝ) (z : ℝ) :=
  (headMass I n w z * (1-headMass I n w z)) / tailCost I n w l z

theorem cutsplit (hi : IntegrableOn f I) (z : ℝ) :
    (∫ t in Iic z, f t ∂volume.restrict I) + (∫ t in Ioi z, f t ∂volume.restrict I) =
      (∫ t in I, f t) :=
  intervalIntegral.integral_Iic_add_Ioi hi.integrable.integrableOn hi.integrable.integrableOn

namespace Model
variable (h : Model I n w l)
include h

theorem T_weight_pos (ht : t ∈ I) : 0 < T I n w t * w t :=
  mul_pos (div_pos (pow_pos (h.dom.pos _ ht) n) h.J_pos) (h.wp _ ht)

theorem centered_int :
    IntegrableOn (fun t => (l t-referenceMean I n w l) * (T I n w t*w t)) I := by
  refine (h.lT_int.integrable.sub (h.T_int.integrable.const_mul (referenceMean I n w l))).congr ?_
  filter_upwards with t
  simp only [Pi.sub_apply]; ring

theorem centered_zero :
    (∫ t in I, (l t-referenceMean I n w l) * (T I n w t*w t)) = 0 := by
  calc
    _ = (∫ t in I,l t*T I n w t*w t) - referenceMean I n w l * mass I w (T I n w) := by
      rw [mass,← integral_const_mul,← integral_sub h.lT_int
        (h.T_int.integrable.const_mul (referenceMean I n w l))]
      apply integral_congr_ae
      filter_upwards with t
      ring
    _ = _ := by rw [h.T_mass,mul_one,referenceMean,sub_self]

theorem tailMass_eq (z : ℝ) :
    (∫ t in Ioi z,T I n w t*w t ∂volume.restrict I) = 1-headMass I n w z := by
  exact eq_sub_of_add_eq' ((cutsplit h.T_int z).trans h.T_mass)

theorem cost_left (z : ℝ) :
    tailCost I n w l z =
      ∫ t in Iic z,(referenceMean I n w l-l t) * (T I n w t*w t) ∂volume.restrict I := by
  have he := (cutsplit h.centered_int z).trans h.centered_zero
  simp_rw [show (fun t => (referenceMean I n w l-l t) * (T I n w t*w t)) =
    fun t => -((l t-referenceMean I n w l)*(T I n w t*w t)) by ext t;ring,
    integral_neg]
  exact eq_neg_of_add_eq_zero_right he

theorem headMass_bounds (z : ℝ) : 0 ≤ headMass I n w z ∧ headMass I n w z ≤ 1 := by
  have hp : 0 ≤ᵐ[volume.restrict I] (fun t => T I n w t*w t) :=
    (ae_restrict_mem h.dom.isOpen.measurableSet).mono fun t ht => (h.T_weight_pos ht).le
  refine ⟨integral_nonneg_of_ae (ae_restrict_of_ae hp),?_⟩
  rw [← sub_nonneg,← h.tailMass_eq]
  exact integral_nonneg_of_ae (ae_restrict_of_ae hp)

end Model

end Planar.TF

