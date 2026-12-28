import BBDTrial
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBD
open Dimension ND Ref BL HI HG JGTV
variable {n : ℕ} {s a r δ c y : ℝ} {W : Set (Space n)} {p : Space n}
  {f g : Space n → ℝ}

/-- Separate the positive heights from the interval between the peaks.
The two endpoint slices can be arbitrary. -/
theorem tail {R S : ℝ → ℝ} {C : ℝ} (hδ : 0<δ) (hR : Integrable R)
    (hp : ∀ y>0, R y=S y) (hz : ∀ y, y< -δ → R y=0)
    (hu : ∀ y∈Ioo (-δ) 0, R y≤C) :
    IntegrableOn S (Ioi 0) ∧ (∫ y, R y) ≤ (∫ y in Ioi 0, S y)+δ*C := by
  have hS : IntegrableOn S (Ioi 0) :=
    hR.integrableOn.congr_fun (fun y hy => hp y hy) measurableSet_Ioi
  have hi := hS.integrable_indicator measurableSet_Ioi
  have hj := ((integrableOn_const (μ:=volume) (s:=Ioo (-δ) 0)
    (C:=C)).mpr (Or.inr measure_Ioo_lt_top)).integrable_indicator measurableSet_Ioo
  have hb : R ≤ᵐ[volume] (Ioi 0).indicator S + (Ioo (-δ) 0).indicator (fun _ => C) := by
    filter_upwards [show ∀ᵐ y : ℝ, y≠0 from by simp [ae_iff],
      show ∀ᵐ y : ℝ, y≠ -δ from by simp [ae_iff]] with y hy hy'
    rw [Pi.add_apply]
    rcases lt_or_gt_of_ne hy with h|h
    · rw [indicator_of_not_mem (show y∉Ioi (0:ℝ) from not_lt.mpr h.le),zero_add]
      rcases lt_or_gt_of_ne hy' with h'|h'
      · rw [hz y h',indicator_of_not_mem (show y∉Ioo (-δ) 0 from fun hh => not_lt.mpr h'.le hh.1)]
      rw [indicator_of_mem (show y∈Ioo (-δ) 0 from ⟨h',h⟩)]
      exact hu _ ⟨h',h⟩
    rw [indicator_of_mem (show y∈Ioi (0:ℝ) from h),indicator_of_not_mem
      (show y∉Ioo (-δ) 0 from fun hh => not_lt.mpr h.le hh.2),add_zero,hp y h]
  refine ⟨hS,(integral_mono_ae hR (hi.add hj) hb).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_indicator measurableSet_Ioi,
    integral_indicator_const _ measurableSet_Ioo,Real.volume_real_Ioo,zero_sub,neg_neg,
    max_eq_left hδ.le,smul_eq_mul]

theorem overhang (hW : PR.Solid W) (hy : y∈Ioo (-δ) 0) (p : Space n) :
    Real.exp (-y)*volume.real (shell W p (T s y+T (-s) δ)) ≤
      Real.exp δ*T (-s) δ^n*volume.real W := by
  have h₀ : 0<T s y+T (-s) δ := by
    have hu := T_pos s (show 0<δ+y by linarith only [hy.1])
    rw [LB.shift_add,add_comm (T (-s) δ)] at hu
    exact pos_of_mul_pos_right hu (Real.exp_pos _).le
  have h₁ : T s y+T (-s) δ≤T (-s) δ :=
    add_le_of_nonpos_left ((T_strict s).monotone hy.2.le |>.trans_eq (T_zero s))
  rw [shell_vol _ _ h₀.le,mul_assoc]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hy.1]))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le h₁ n) hW.pos.le)
    (mul_nonneg (pow_pos h₀ n).le hW.pos.le) (Real.exp_pos _).le

end Planar.BBD

