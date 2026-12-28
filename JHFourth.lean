import JHUnconditional

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem U_fourth (hn : 0 < n) :
    Integrable (fun z => U n z^4) (raw n) ∧
    (∫ z, U n z^4 ∂raw n) = 3 + 6/(n:ℝ) := by
  have he : (fun z => U n z^4) = fun z =>
      (S n z^4 - (4*(n:ℝ))*S n z^3 + (6*(n:ℝ)^2)*S n z^2 -
        (4*(n:ℝ)^3)*S n z + (n:ℝ)^4)/(n:ℝ)^2 := by
    ext z
    rw [U,div_pow,show Real.sqrt (n:ℝ)^4 = (Real.sqrt n^2)^2 by ring,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hi := (S_moment hn 4).1
  have hj := (S_moment hn 3).1.const_mul (4*(n:ℝ))
  have hk := (S_moment hn 2).1.const_mul (6*(n:ℝ)^2)
  have hl := (S_int_raw hn).const_mul (4*(n:ℝ)^3)
  have hs := ((hi.sub hj).add hk).sub hl
  rw [he]
  refine ⟨(hs.add (integrable_const _)).div_const _,?_⟩
  erw [integral_div,integral_add hs (integrable_const _),integral_sub ((hi.sub hj).add hk) hl,
    integral_add (hi.sub hj) hk,integral_sub hi hj,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul,
    S_moment_step hn 3,S_moment_step hn 2,S_square hn,S_mean hn]
  push_cast
  field_simp
  ring

theorem U_ui_bound (hn : 0 < n) (ha : 0 < a) :
    (∫ z in {z | a ≤ U n z^2}, U n z^2 ∂raw n) ≤ 9/a := by
  let A := {z | a ≤ U n z^2}
  have hp : (∫ z in A, U n z^2 ∂raw n) ≤ ∫ z in A, U n z^4/a ∂raw n := by
    apply setIntegral_mono_on (U_square hn).1.integrableOn ((U_fourth hn).1.div_const _).integrableOn
      ((U_meas n).pow_const _ measurableSet_Ici)
    intro z hz
    rw [le_div_iff₀ ha]
    nlinarith only [mul_le_mul_of_nonneg_left (show a ≤ U n z^2 from hz) (sq_nonneg (U n z))]
  apply hp.trans
  rw [integral_div]
  apply div_le_div_of_nonneg_right _ ha.le
  apply (setIntegral_le_integral (U_fourth hn).1
    (Eventually.of_forall (fun z => by positivity))).trans
  rw [(U_fourth hn).2]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [div_le_self (by norm_num : (0:ℝ)≤6) hn']

end Planar.JH
