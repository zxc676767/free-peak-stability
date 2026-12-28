import TCBase

/-! Evaluating the distance on the initial interval gives a lower estimate using only the lifted law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {f g X w l : ℝ → ℝ} {a c t u x y z C : ℝ} {n : ℕ}

theorem prefix_variation (hi : IntegrableOn g I) (he : (∫ t in I,g t) = 0) (z : ℝ) :
    (∫ t in Iic z,g t ∂volume.restrict I) ≤ (∫ t in I,|g t|)/2 := by
  have h₀ := (cutsplit hi z).trans he
  have h₁ : (∫ t in Iic z,g t ∂volume.restrict I) ≤
      ∫ t in Iic z, |g t| ∂volume.restrict I :=
    integral_mono hi.integrable.integrableOn hi.integrable.abs.integrableOn (fun _ => le_abs_self _)
  have h₂ : -(∫ t in Ioi z,g t ∂volume.restrict I) ≤
      ∫ t in Ioi z,|g t| ∂volume.restrict I := by
    rw [← integral_neg]
    exact integral_mono hi.integrable.neg.integrableOn hi.integrable.abs.integrableOn
      (fun _ => neg_le_abs _)
  rw [← cutsplit hi.integrable.abs z]
  linarith only [h₀,h₁,h₂]

namespace Model
variable (h : Model I n w l)
include h

theorem U_left (ha : a ∈ I) (ht : t ∈ I) (hle : t ≤ a) :
    U I n w a t * F I n w a = T I n w t := by
  rw [U,clip,if_neg (h.dom.pos _ ha).ne',min_eq_left
    (pow_le_pow_left₀ (h.dom.pos _ ht).le hle n),F_clip _ _ _ (h.dom.pos _ ha),T]
  have hm := h.mass_pos (mem_insert_of_mem (0:ℝ) ha)
  have hj := h.J_pos
  field_simp

theorem lower_D (ha : a ∈ I) :
    headMass I n w a * (1-F I n w a) ≤ D I n w (U I n w a) * F I n w a := by
  let g := fun t => U I n w a t*w t - T I n w t*w t
  have hi : IntegrableOn g I := (h.U_int a).sub h.T_int
  have h₀ : (∫ t in I,g t) = 0 := by
    unfold g
    rw [integral_sub (h.U_int a) h.T_int]
    exact sub_eq_zero.mpr ((h.U_mass (mem_insert_of_mem _ ha)).trans h.T_mass.symm)
  have he : (∫ t in I,|g t|)/2 = D I n w (U I n w a) := by
    unfold D
    congr 1
    apply setIntegral_congr_fun h.dom.isOpen.measurableSet
    intro t ht
    simp only [g,← sub_mul,abs_mul,abs_of_pos (h.wp t ht),abs_sub_comm]
  rw [← he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (prefix_variation hi h₀ a) (h.F_pos ha).le)
  rw [headMass,← integral_mul_const,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic,
    ae_restrict_of_ae (ae_restrict_mem h.dom.isOpen.measurableSet)] with t ht ht'
  unfold g
  linarith only [congrArg (fun u => u*w t) (h.U_left ha ht' ht)]

end Model

end Planar.TF

