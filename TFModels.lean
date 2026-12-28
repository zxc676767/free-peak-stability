import TFBase

/-! Integrability and normalization of the model profiles. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {R S X Y w l p : ℝ → ℝ} {a b t x y C θ : ℝ} {n : ℕ}

theorem T_cont (I : Set ℝ) (n : ℕ) (w : ℝ → ℝ) : Continuous (T I n w) :=
  (continuous_id.pow n).div_const _

theorem clip_cont (n : ℕ) (a : ℝ) : Continuous (clip n a) := by
  unfold clip
  by_cases h : a = 0
  · simp only [if_pos h]; exact continuous_const
  simp only [if_neg h]; fun_prop

theorem U_cont (I : Set ℝ) (n : ℕ) (w : ℝ → ℝ) (a : ℝ) : Continuous (U I n w a) :=
  (clip_cont n a).div_const _

theorem positive_integral (hd : Dom I) (hc : ContinuousOn X I) (hi : IntegrableOn X I)
    (hn : ∀ t ∈ I, 0 ≤ X t) (hx : x ∈ I) (hp : 0 < X x) :
    0 < ∫ t in I, X t := by
  have ha : 0 ≤ᵐ[volume.restrict I] X :=
    (ae_restrict_mem hd.isOpen.measurableSet).mono (fun y hy => hn y hy)
  refine lt_of_le_of_ne (integral_nonneg_of_ae ha) (fun h => hp.ne' ?_)
  exact Measure.eqOn_open_of_ae_eq ((integral_eq_zero_iff_of_nonneg_ae ha hi).mp h.symm)
    hd.isOpen hc continuousOn_const hx

theorem strict_integral (hd : Dom I) (hc : ContinuousOn X I) (hc' : ContinuousOn Y I)
    (hi : IntegrableOn X I) (hi' : IntegrableOn Y I) (hn : ∀ t ∈ I, X t ≤ Y t)
    (hx : x ∈ I) (hp : X x < Y x) : (∫ t in I, X t) < ∫ t in I, Y t := by
  rw [← sub_pos,← integral_sub hi' hi]
  exact positive_integral hd (hc'.sub hc) (hi'.sub hi) (fun _ ht => sub_nonneg.mpr (hn _ ht))
    hx (sub_pos.mpr hp)

theorem pow_envelope (n : ℕ) (ht : 0 < t) : |t^n| ≤ (1+t)^n := by
  rw [abs_of_pos (pow_pos ht _)]
  exact pow_le_pow_left₀ ht.le (by linarith) _

theorem clip_envelope (n : ℕ) (h : 0 ≤ a) (ht : 0 < t) : |clip n a t| ≤ (1+t)^n := by
  by_cases ha : a = 0
  · rw [clip,if_pos ha,abs_one]; exact one_le_pow₀ (by linarith)
  rw [clip,if_neg ha]
  rw [abs_of_nonneg (le_min (pow_nonneg ht.le n) (pow_nonneg h n))]
  exact (min_le_left _ _).trans (pow_le_pow_left₀ ht.le (by linarith) n)

namespace Model
variable (h : Model I n w l)
include h

theorem bound_int (hp : ContinuousOn p I) (hi : IntegrableOn (fun t => p t*(1+t)^n*w t) I)
    (hc : ContinuousOn X I) (hb : ∀ t ∈ I, |X t| ≤ (1+t)^n) :
    IntegrableOn (fun t => p t*X t*w t) I := by
  refine hi.abs.mono' (((hp.mul hc).mul h.wc).aestronglyMeasurable h.dom.isOpen.measurableSet) ?_
  filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
  have ht' := h.dom.pos _ ht
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ (1+t)^n by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb t ht) (abs_nonneg _))
    (abs_nonneg _)

theorem wi' : IntegrableOn (fun t => 1*(1+t)^n*w t) I := by simpa using h.wi

theorem w_int : IntegrableOn w I := by
  simpa only [one_mul] using h.bound_int (p:=fun _ => 1) continuousOn_const h.wi'
    (X:=fun _ => 1) continuousOn_const (fun t ht => by
      rw [abs_one]; exact one_le_pow₀ (le_add_of_nonneg_right (h.dom.pos t ht).le))

theorem lw_int : IntegrableOn (fun t => l t*w t) I := by
  simpa only [mul_one] using h.bound_int h.lc h.li (X:=fun _ => 1) continuousOn_const
    (fun t ht => by
      rw [abs_one]; exact one_le_pow₀ (le_add_of_nonneg_right (h.dom.pos t ht).le))

theorem pow_int : IntegrableOn (fun t => t^n*w t) I := by
  simpa only [one_mul] using h.bound_int (p:=fun _ => 1) continuousOn_const h.wi'
    (X:=fun t => t^n) (continuous_id.pow n).continuousOn
    (fun t ht => pow_envelope n (h.dom.pos t ht))

theorem lpow_int : IntegrableOn (fun t => l t*t^n*w t) I :=
  h.bound_int h.lc h.li (continuous_id.pow n).continuousOn
    (fun t ht => pow_envelope n (h.dom.pos t ht))

theorem clip_int (a : ℝ) : IntegrableOn (fun t => clip n a t*w t) I := by
  by_cases ha : 0 ≤ a
  · simpa only [one_mul] using h.bound_int (p:=fun _ => 1) continuousOn_const h.wi'
      (clip_cont n a).continuousOn (fun t ht => clip_envelope n ha (h.dom.pos t ht))
  refine ((h.pow_int.abs).add (h.w_int.abs.const_mul |a^n|)).mono'
    (((clip_cont n a).continuousOn.mul h.wc).aestronglyMeasurable h.dom.isOpen.measurableSet) ?_
  filter_upwards with t
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,clip,if_neg (show a ≠ 0 by linarith)]
  rcases le_total (t^n) (a^n) with hl|hl
  · rw [min_eq_left hl]; exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right hl]; exact le_add_of_nonneg_left (by positivity)

theorem lclip_int (a : ℝ) : IntegrableOn (fun t => l t*clip n a t*w t) I := by
  by_cases ha : 0 ≤ a
  · exact h.bound_int h.lc h.li (clip_cont n a).continuousOn
      (fun t ht => clip_envelope n ha (h.dom.pos t ht))
  refine ((h.lpow_int.abs).add (h.lw_int.abs.const_mul |a^n|)).mono'
    (((h.lc.mul (clip_cont n a).continuousOn).mul h.wc).aestronglyMeasurable
      h.dom.isOpen.measurableSet) ?_
  filter_upwards with t
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,clip,if_neg (show a ≠ 0 by linarith)]
  rcases le_total (t^n) (a^n) with hl|hl
  · rw [min_eq_left hl]; exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right hl,mul_right_comm |l t|,mul_comm _ |a^n|]
  exact le_add_of_nonneg_left (by positivity)

theorem clip_pos (ha : a ∈ insert 0 I) (ht : t ∈ I) : 0 < clip n a t := by
  rw [clip]; split
  · exact zero_lt_one
  next he =>
    exact lt_min (pow_pos (h.dom.pos t ht) n)
      (pow_pos (h.dom.pos _ ((mem_insert_iff.mp ha).resolve_left he)) n)

theorem J_pos : 0 < J I n w := by
  obtain ⟨x,hx⟩ := h.dom.nonempty
  exact positive_integral h.dom ((continuous_id.pow n).continuousOn.mul h.wc) h.pow_int
    (fun t ht => (mul_pos (pow_pos (h.dom.pos _ ht) n) (h.wp t ht)).le) hx
    (mul_pos (pow_pos (h.dom.pos _ hx) n) (h.wp _ hx))

theorem mass_pos (ha : a ∈ insert 0 I) : 0 < mass I w (clip n a) := by
  obtain ⟨x,hx⟩ := h.dom.nonempty
  exact positive_integral h.dom ((clip_cont n a).continuousOn.mul h.wc) (h.clip_int a)
    (fun _ ht => (mul_pos (h.clip_pos ha ht) (h.wp _ ht)).le) hx
    (mul_pos (h.clip_pos ha hx) (h.wp _ hx))

theorem T_mass : mass I w (T I n w) = 1 := by
  simp only [mass,T,div_mul_eq_mul_div,integral_div]
  exact div_self h.J_pos.ne'

theorem U_mass (ha : a ∈ insert 0 I) : mass I w (U I n w a) = 1 := by
  simp only [mass,U,div_mul_eq_mul_div,integral_div]
  exact div_self (h.mass_pos ha).ne'

theorem T_int : IntegrableOn (fun t => T I n w t*w t) I := by
  simp only [T,div_mul_eq_mul_div]
  exact h.pow_int.integrable.div_const _

theorem U_int (a : ℝ) : IntegrableOn (fun t => U I n w a t*w t) I := by
  simp only [U,div_mul_eq_mul_div]
  exact (h.clip_int a).integrable.div_const _

theorem lT_int : IntegrableOn (fun t => l t*T I n w t*w t) I := by
  simp only [T,← mul_div_assoc,div_mul_eq_mul_div]
  exact h.lpow_int.integrable.div_const _

theorem lU_int (a : ℝ) : IntegrableOn (fun t => l t*U I n w a t*w t) I := by
  simp only [U,← mul_div_assoc,div_mul_eq_mul_div]
  exact (h.lclip_int a).integrable.div_const _

end Model

end Planar.TF
