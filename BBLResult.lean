import BBKBase

noncomputable section
open Set
namespace Planar.BBL
open BBK

theorem derA (x : ℝ) : HasDerivAt A (Real.exp (-x)*x^3) x := by
  have h := hasDerivAt_id' x
  have hd := (((h.const_mul 6).const_add 6).add ((h.pow 2).const_mul 3)).add (h.pow 3)
  convert (h.neg.exp.mul hd).const_sub 6 using 1
  ring

theorem derB (x : ℝ) : HasDerivAt B (3*Real.exp (-x)*x^2) x := by
  have h := hasDerivAt_id' x
  have hd := ((h.const_mul 6).const_add 6).add ((h.pow 2).const_mul 3)
  convert (h.neg.exp.mul hd).const_sub 6 using 1
  ring

theorem mono : StrictMonoOn A (Ioi 0) ∧ StrictMonoOn B (Ioi 0) := by
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun x _ => (derA x).continuousAt.continuousWithinAt)
    intro x hx
    have hx' : 0<x := interior_subset hx
    rw [(derA x).deriv]
    positivity
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun x _ => (derB x).continuousAt.continuousWithinAt)
  intro x hx
  have hx' : 0<x := interior_subset hx
  rw [(derB x).deriv]
  positivity

theorem derP (x : ℝ) : HasDerivAt p (Real.exp (-x)*x^2*(3-x)/9) x := by
  have h := hasDerivAt_id' x
  convert (h.neg.exp.mul (h.pow 3)).div_const 9 using 1
  ring

theorem derQ (x : ℝ) : HasDerivAt q (Real.exp (-x)*x*(2-x)/3) x := by
  have h := hasDerivAt_id' x
  convert (h.neg.exp.mul (h.pow 2)).div_const 3 using 1
  ring

theorem p_inc : MonotoneOn p (Iic 3) := by
  apply monotoneOn_of_deriv_nonneg (convex_Iic _)
    (fun x _ => (derP x).continuousAt.continuousWithinAt)
    (fun x _ => (derP x).differentiableAt.differentiableWithinAt)
  intro x hx
  have hx' : x≤3 := mem_Iic.mp (interior_subset hx)
  rw [(derP x).deriv]
  exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx')) (by norm_num)

theorem p_dec : AntitoneOn p (Ici 3) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x _ => (derP x).continuousAt.continuousWithinAt)
    (fun x _ => (derP x).differentiableAt.differentiableWithinAt)
  intro x hx
  have hx' : 3≤x := interior_subset hx
  rw [(derP x).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx')) (by norm_num)

theorem q_dec : AntitoneOn q (Ici 2) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x _ => (derQ x).continuousAt.continuousWithinAt)
    (fun x _ => (derQ x).differentiableAt.differentiableWithinAt)
  intro x hx
  have hx' : 2≤x := interior_subset hx
  have h₀ : 0≤x := le_trans (by norm_num) hx'
  rw [(derQ x).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx')) (by norm_num)

theorem prices (y z : ℝ) (hy : y∈Icc (29/10:ℝ) (23/5)) (hz : z∈Icc (2:ℝ) (29/14))
    (h₁ : 108/1000 < p (29/10)) (h₂ : 108/1000 < p (23/5)) (h₃ : p 3 < 181/1000)
    (h₄ : 108/1000 < q (29/14)) (h₅ : q 2 < 181/1000) :
    p y ∈ Ioo (108/1000:ℝ) (181/1000) ∧ q z ∈ Ioo (108/1000:ℝ) (181/1000) := by
  constructor
  · rcases le_total y 3 with h|h
    · exact ⟨h₁.trans_le (p_inc (hy.1.trans h) h hy.1),
        (p_inc h right_mem_Iic h).trans_lt h₃⟩
    exact ⟨h₂.trans_le (p_dec h (h.trans hy.2) hy.2),
      (p_dec left_mem_Ici h h).trans_lt h₃⟩
  exact ⟨h₄.trans_le (q_dec hz.1 (hz.1.trans hz.2) hz.2),
    (q_dec left_mem_Ici hz.1 hz.1).trans_lt h₅⟩

end Planar.BBL