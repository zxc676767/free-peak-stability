import TFCross
import TUF
import TUFraction

/-! Continuity of the plateau and deficit, including the case of a zero cutoff. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {g w l : ℝ → ℝ} {a c t x y : ℝ} {n : ℕ}

theorem unitClip_eq (hd : Dom I) (n : ℕ) (ha : a ∈ insert 0 I) (ht : t ∈ I) :
    unitClip n a t = clip n a t / cap n a := by
  have ht' := hd.pos _ ht
  have ht₀ := pow_pos ht' n
  unfold unitClip clip cap
  by_cases e : a = 0
  · subst a
    have ho : (0:ℝ)^n ≤ t^n := pow_le_pow_left₀ le_rfl ht'.le n
    rw [if_pos rfl,if_pos rfl,max_eq_left ho,div_self ht₀.ne',div_one]
  have ha' := pow_pos (hd.pos _ ((mem_insert_iff.mp ha).resolve_left e)) n
  rw [if_neg e,if_neg e]
  rcases le_total (t^n) (a^n) with h|h
  · rw [max_eq_right h,min_eq_left h]
  rw [max_eq_left h,min_eq_right h,div_self ht₀.ne',div_self ha'.ne']

theorem unitClip_mass (hd : Dom I) (n : ℕ) (g : ℝ → ℝ) (ha : a ∈ insert 0 I) :
    mass I g (unitClip n a) = mass I g (clip n a) / cap n a := by
  rw [mass,mass,← integral_div]
  apply setIntegral_congr_fun hd.isOpen.measurableSet
  intro t ht
  dsimp only
  rw [unitClip_eq hd n ha ht,div_mul_eq_mul_div]

namespace Model
variable (h : Model I n w l)
include h

theorem unitClip_pos (ha : a ∈ insert 0 I) : 0 < mass I w (unitClip n a) := by
  rw [unitClip_mass h.dom n w ha]
  exact div_pos (h.mass_pos ha) (h.cap_pos ha)

theorem plateau_cont : ContinuousOn (plateau I n w) (insert 0 I) := by
  refine ((unitClip_integral h.dom n h.w_int).continuousOn.inv₀
    (fun _ ha => (h.unitClip_pos ha).ne')).congr ?_
  intro a ha
  simp only [Pi.inv_apply,unitClip_mass h.dom n w ha,inv_div,plateau]

theorem d_cont : ContinuousOn (fun a => d I n w l (U I n w a)) (insert 0 I) := by
  refine (continuousOn_const (c:=referenceMean I n w l) |>.sub
    ((unitClip_integral h.dom n h.lw_int).continuousOn.div
      (unitClip_integral h.dom n h.w_int).continuousOn (fun _ ha => (h.unitClip_pos ha).ne'))).congr ?_
  intro a ha
  dsimp only [Pi.div_apply]
  rw [h.d_formula,unitClip_mass h.dom n _ ha,unitClip_mass h.dom n _ ha,
    div_div_div_cancel_right₀ (h.cap_pos ha).ne']
  congr 2
  apply integral_congr_ae
  filter_upwards with t
  ring

end Model

end Planar.TF

