import TCBase

/-! An exact decomposition of F and of the scaled deficit into lifted head and tail integrals. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {f g X w l : ℝ → ℝ} {a c t u x y z C : ℝ} {n : ℕ}

namespace Model
variable (h : Model I n w l)
include h

theorem split_clip (ha : a ∈ I) (hg : Good I n g) :
    mass I g (clip n a) / J I n w =
      (∫ t in Iic a, T I n w t*g t ∂volume.restrict I) +
      T I n w a * (∫ t in Ioi a,g t ∂volume.restrict I) := by
  have hp := h.dom.pos _ ha
  have hi := (fit_clip h.dom n (mem_insert_of_mem _ ha)).integrable h.dom hg
  rw [mass,← cutsplit hi a,add_div,← integral_div,← integral_div,← integral_const_mul]
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic,
      ae_restrict_of_ae (ae_restrict_mem h.dom.isOpen.measurableSet)] with t ht ht'
    rw [clip,if_neg hp.ne',min_eq_left (pow_le_pow_left₀ (h.dom.pos _ ht').le ht n),
      T,div_mul_eq_mul_div]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [clip,if_neg hp.ne',min_eq_right (pow_le_pow_left₀ hp.le (le_of_lt ht) n),
      T,div_mul_eq_mul_div]

theorem F_split (ha : a ∈ I) :
    F I n w a = headMass I n w a + T I n w a * (∫ t in Ioi a,w t ∂volume.restrict I) := by
  rw [F_clip _ _ _ (h.dom.pos _ ha)]
  exact h.split_clip ha h.wi

theorem cost_split (a : ℝ) :
    tailCost I n w l a = referenceMean I n w l * headMass I n w a -
      ∫ t in Iic a,T I n w t*(l t*w t) ∂volume.restrict I := by
  rw [h.cost_left,headMass,← integral_const_mul,
    ← integral_sub (h.T_int.integrable.const_mul (referenceMean I n w l)).integrableOn
      (h.fit_T.integrable h.dom h.good_l).integrable.integrableOn]
  apply integral_congr_ae
  filter_upwards with t
  ring

theorem cost_identity (ha : a ∈ I) :
    d I n w l (U I n w a) * F I n w a =
      tailCost I n w l a + referenceMean I n w l *
        (T I n w a * (∫ t in Ioi a,w t ∂volume.restrict I)) -
        T I n w a * (∫ t in Ioi a,l t*w t ∂volume.restrict I) := by
  have hm := h.mass_pos (mem_insert_of_mem (0:ℝ) ha)
  have he : (∫ t in I,l t*clip n a t*w t) = mass I (fun t => l t*w t) (clip n a) := by
    apply integral_congr_ae
    filter_upwards with t
    ring
  rw [h.d_formula,he,sub_mul]
  conv_lhs =>
    rhs
    rw [F_clip _ _ _ (h.dom.pos _ ha),← mul_div_assoc,div_mul_cancel₀ _ hm.ne']
  rw [h.F_split ha,h.split_clip ha h.good_l,h.cost_split]
  ring

end Model

end Planar.TF

