import TFModels

/-! Pairing weights of finite polynomially weighted mass with power profiles. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {R S X Y w l p : ℝ → ℝ} {a b t x y C θ : ℝ} {n : ℕ}

def Good (I : Set ℝ) (n : ℕ) (p : ℝ → ℝ) :=
  IntegrableOn (fun t => (1+t)^n*p t) I

structure Fit (I : Set ℝ) (n : ℕ) (X : ℝ → ℝ) : Prop where
  cont : ContinuousOn X I
  bound : ∃ M : ℝ, ∀ t ∈ I, |X t| ≤ M*(1+t)^n

theorem Fit.integrable (h : Fit I n X) (hd : Dom I) (hp : Good I n p) :
    IntegrableOn (fun t => X t*p t) I := by
  obtain ⟨M,hm⟩ := h.bound
  have hi := (show Integrable (fun t => (1+t)^n*p t) (volume.restrict I) from hp)
  have hx : AEStronglyMeasurable p (volume.restrict I) := by
    refine (hi.aestronglyMeasurable.mul
      (show Measurable (fun t : ℝ => ((1+t)^n)⁻¹) by fun_prop).aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with t ht
    have ht' := hd.pos _ ht
    rw [Pi.mul_apply,← div_eq_mul_inv,mul_div_cancel_left₀ _ (by positivity)]
  refine (hi.abs.const_mul M).mono'
    ((h.cont.aestronglyMeasurable hd.isOpen.measurableSet).mul hx) ?_
  filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with t ht
  have ht' := hd.pos _ ht
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ (1+t)^n by positivity)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm t ht) (abs_nonneg _)

theorem Fit.div_const (h : Fit I n X) (b : ℝ) : Fit I n (fun t => X t/b) := by
  obtain ⟨M,hM⟩ := h.bound
  refine ⟨h.cont.div_const _,M/|b|,?_⟩
  intro t ht
  rw [abs_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hM _ ht) (abs_nonneg _)

theorem fit_unit (hd : Dom I) (n : ℕ) : Fit I n (fun _ => 1) :=
  ⟨continuousOn_const,1,fun t ht => by
    rw [abs_one,one_mul]; exact one_le_pow₀ (le_add_of_nonneg_right (hd.pos t ht).le)⟩

theorem fit_pow (hd : Dom I) (n : ℕ) : Fit I n (fun t => t^n) :=
  ⟨(continuous_id.pow n).continuousOn,1,fun t ht => by
    rw [one_mul]; exact pow_envelope n (hd.pos _ ht)⟩

theorem fit_clip (hd : Dom I) (n : ℕ) (ha : a ∈ insert 0 I) : Fit I n (clip n a) := by
  have ha' : 0 ≤ a := by
    rcases mem_insert_iff.mp ha with rfl|ha
    · exact le_rfl
    exact (hd.pos _ ha).le
  exact ⟨(clip_cont n a).continuousOn,1,fun t ht => by
    rw [one_mul]; exact clip_envelope n ha' (hd.pos _ ht)⟩

theorem fit_adm (hd : Dom I) (hr : Adm I R) (n : ℕ) : Fit I n (fun t => R t^n) := by
  obtain ⟨M,_,hM⟩ := hr.bound hd
  refine ⟨(hr.cont hd).pow n,M^n,?_⟩
  intro t ht
  rw [abs_of_nonneg (pow_nonneg (hr.nn _ ht) _),← mul_pow]
  exact pow_le_pow_left₀ (hr.nn _ ht) (hM t ht) _

theorem Good.sub (hp : Good I n p) (hl : Good I n l) : Good I n (p-l) := by
  unfold Good
  simp only [Pi.sub_apply,mul_sub]
  exact Integrable.sub hp hl

theorem Good.scale (hp : Good I n p) (c : ℝ) : Good I n (fun t => c*p t) := by
  unfold Good
  simp_rw [mul_left_comm _ c]
  exact Integrable.const_mul hp _

theorem Good.int (hp : Good I n p) (hd : Dom I) : IntegrableOn p I := by
  simpa only [one_mul] using (fit_unit hd n).integrable hd hp

theorem mass_div (I : Set ℝ) (p X : ℝ → ℝ) (b : ℝ) :
    mass I p (fun t => X t/b) = mass I p X / b := by
  simp only [mass,div_mul_eq_mul_div,integral_div]

theorem mass_scale (I : Set ℝ) (p X : ℝ → ℝ) (b : ℝ) :
    mass I (fun t => b*p t) X = b*mass I p X := by
  simp only [mass,mul_left_comm _ b,integral_const_mul]

theorem mass_sub (hd : Dom I) (hx : Fit I n X) (hp : Good I n p) (hl : Good I n l) :
    mass I (p-l) X = mass I p X - mass I l X := by
  simp only [mass,Pi.sub_apply,mul_sub,integral_sub (hx.integrable hd hp) (hx.integrable hd hl)]

namespace Model
variable (h : Model I n w l)
include h

theorem fit_T : Fit I n (T I n w) := (fit_pow h.dom n).div_const _
theorem fit_U (ha : a ∈ insert 0 I) : Fit I n (U I n w a) := (fit_clip h.dom n ha).div_const _

theorem good_l : Good I n (fun t => l t*w t) := by
  unfold Good
  simp only [← mul_assoc,mul_comm _ (l _)]
  exact h.li

theorem deficit (hx : Fit I n X) :
    d I n w l X = mass I (fun t => l t*w t) (T I n w) - mass I (fun t => l t*w t) X := by
  rw [mass,mass,← integral_sub (h.fit_T.integrable h.dom h.good_l) (hx.integrable h.dom h.good_l)]
  apply integral_congr_ae
  filter_upwards with t
  ring

end Model

end Planar.TF
