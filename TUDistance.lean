import TUHeight

/-! The overlap identity gives the exact distance, and strict crossing gives positive deficit. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {g w l : ℝ → ℝ} {a c t x y : ℝ} {n : ℕ}

namespace Model
variable (h : Model I n w l)
include h

theorem D_eq (ha : a ∈ insert 0 I) :
    D I n w (U I n w a) = 1 - F I n w (b I n w a) := by
  let z := b I n w a
  have hz := h.dom.pos _ (h.b_mem ha)
  have hp := h.F_integrable hz.le
  have hi : IntegrableOn (fun t => T I n w t * w t + U I n w a t * w t) I :=
    h.T_int.integrable.add (h.U_int a)
  have he : (∫ t in I, |T I n w t - U I n w a t| * w t) =
      (mass I w (T I n w) + mass I w (U I n w a)) - 2 * F I n w z := by
    rw [F,mass,mass,mass,← integral_add h.T_int (h.U_int a),← integral_div,
      ← integral_const_mul,← integral_sub hi
        ((hp.integrable.div_const (J I n w)).const_mul 2)]
    apply setIntegral_congr_fun h.dom.isOpen.measurableSet
    intro t ht
    dsimp only [z]
    rw [← div_mul_eq_mul_div,← h.overlap ha ht]
    rcases le_total (T I n w t) (U I n w a t) with e|e
    · rw [abs_of_nonpos (sub_nonpos.mpr e),min_eq_left e]; ring
    rw [abs_of_nonneg (sub_nonneg.mpr e),min_eq_right e]; ring
  rw [D,he,h.T_mass,h.U_mass ha]
  unfold z
  ring

theorem F_lt_one (ha : a ∈ I) : F I n w a < 1 := by
  rw [F_clip _ _ _ (h.dom.pos _ ha),div_lt_one h.J_pos]
  exact h.clipped_lt ha

theorem D_pos (ha : a ∈ insert 0 I) : 0 < D I n w (U I n w a) := by
  rw [h.D_eq ha]
  exact sub_pos.mpr (h.F_lt_one (h.b_mem ha))

theorem d_pos (ha : a ∈ insert 0 I) : 0 < d I n w l (U I n w a) := by
  let z := b I n w a
  let q := fun t => T I n w t - U I n w a t
  have hz : z ∈ I := h.b_mem ha
  have he : T I n w z = plateau I n w a := h.b_cross ha
  have hq : ContinuousOn q I := ((T_cont I n w).sub (U_cont I n w a)).continuousOn
  have hi : IntegrableOn (fun t => q t * w t) I := by
    unfold q; simp_rw [sub_mul]
    exact h.T_int.sub (h.U_int a)
  have hj : IntegrableOn (fun t => l t * q t * w t) I := by
    unfold q; simp_rw [mul_sub,sub_mul]
    exact h.lT_int.sub (h.lU_int a)
  have hv : IntegrableOn (fun t => (l t-l z)*q t*w t) I := by
    apply (hj.integrable.sub (hi.integrable.const_mul (l z))).congr
    filter_upwards with t
    simp only [Pi.sub_apply]; ring
  have hM : (∫ t in I, q t*w t) = 0 := by
    unfold q; simp_rw [sub_mul]
    rw [integral_sub h.T_int (h.U_int a)]
    exact sub_eq_zero.mpr (h.T_mass.trans (h.U_mass ha).symm)
  have eq : d I n w l (U I n w a) = ∫ t in I, (l t-l z)*q t*w t := by
    calc
      _ = (∫ t in I, l t*q t*w t) - l z * (∫ t in I, q t*w t) := by rw [hM,mul_zero,sub_zero];rfl
      _ = _ := by
        rw [← integral_const_mul,← integral_sub hj (hi.integrable.const_mul (l z))]
        apply integral_congr_ae
        filter_upwards with t
        ring
  have e (t) (ht : t ∈ I) (hlt : z < t) : 0 < (l t-l z)*q t*w t :=
    mul_pos (mul_pos (sub_pos.mpr (h.ls hz ht hlt))
      (sub_pos.mpr ((h.above ha ht).mpr (he.symm.trans_lt (h.T_strict hz ht hlt))))) (h.wp _ ht)
  obtain ⟨x,hx,hlt⟩ := h.dom.lt hz
  rw [eq]
  apply positive_integral h.dom (((h.lc.sub continuousOn_const).mul hq).mul h.wc)
    hv _ hx (e x hx hlt)
  intro t ht
  rcases lt_trichotomy t z with hl|hl|hl
  · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h.ls ht hz hl).le)
      (sub_nonpos.mpr ((h.under ha ht).mpr ((h.T_strict ht hz hl).trans_eq he)).le)) (h.wp _ ht).le
  · simp [hl]
  exact (e t ht hl).le

end Model

end Planar.TF

