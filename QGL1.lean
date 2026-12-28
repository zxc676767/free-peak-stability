import QGHeight

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QG
variable {n : ℕ} {a b x y z t : ℝ}


def err (n : ℕ) := (2 + 2/TG.K)/Real.sqrt (n:ℝ)

theorem l1_error (hn : 0 < n) :
    TS.height n 0 * (∫ x, |TS.shape n 0 x - TG.G x|) ≤ err n := by
  let b := 1/Real.sqrt (n:ℝ)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := (div_le_one (by positivity : 0 < Real.sqrt (n:ℝ))).mpr (root_large hn)
  let A := Icc (-(1/2:ℝ)) (1/2)
  let F := A.indicator (fun _ => b)
  have hi : Integrable F := by
    unfold F
    rw [integrable_indicator_iff measurableSet_Icc, integrableOn_const]
    exact Or.inr (by simp [A, Real.volume_Icc])
  have he : (∫ x, F x) = b := by
    unfold F
    rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul]
    norm_num [A,Real.volume_real_Icc]
  have ht : Integrable (fun x => x*TS.shape n 0 x-x*TG.G x) := (shape_first hn).sub TG.G_first
  have h : (∫ x, |TS.shape n 0 x - TG.G x|) ≤
      ∫ x, 2*(x*TS.shape n 0 x-x*TG.G x) + F x := by
    apply integral_mono ((shape_int hn).sub TG.G_int).abs ((ht.const_mul 2).add hi)
    intro x
    dsimp only
    rw [param_eq hn]
    exact point_error hb hb' x
  rw [integral_add (ht.const_mul _) hi,he,integral_const_mul,
    integral_sub (shape_first hn) TG.G_first,TG.mean_zero,sub_zero] at h
  refine (mul_le_mul_of_nonneg_left h (height_pos hn).le).trans ?_
  rw [mul_add,mul_left_comm _ 2,shape_mean hn]
  have hh := mul_le_mul_of_nonneg_right (height_le hn) hb.le
  unfold b at *
  unfold err
  rw [add_div]
  simp only [div_eq_mul_inv,one_mul] at hh ⊢
  linarith only [hh]

end Planar.QG
