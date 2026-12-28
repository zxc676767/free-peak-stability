import MASpectral

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


def strain (X : Space n → Space n) (x : Space n) : Op n :=
  fderiv ℝ X x - ContinuousLinearMap.id ℝ (Space n)

theorem strain_meas (X : Space n → Space n) : Measurable (strain X) :=
  (measurable_fderiv ℝ X).sub measurable_const

def cost (L : Op n) : ℝ := hs2 L / (1 + hs2 L/2)

theorem cost_nonneg (L : Op n) : 0 ≤ cost L := by
  have := hs2_nonneg L
  unfold cost
  positivity

theorem cost_cont : Continuous (cost (n:=n)) := by
  refine hs2_cont.div (continuous_const.add (hs2_cont.div_const _)) ?_
  intro L
  have := hs2_nonneg L
  positivity

theorem det_cost {d : ℝ} {L : Op n} (h : d ≤ Real.exp (-hs2 L/2)) :
    cost L ≤ 2*(1-d) := by
  have hz := hs2_nonneg L
  have hh : d * (1+hs2 L/2) ≤ 1 := by
    refine (mul_le_mul h (by linarith only [Real.add_one_le_exp (hs2 L/2)] :
      1+hs2 L/2 ≤ Real.exp (hs2 L/2)) (by positivity) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,neg_div,neg_add_cancel,Real.exp_zero]
  rw [cost,div_le_iff₀ (by positivity : 0<1+hs2 L/2)]
  linarith only [hh]

theorem Transport.cost_bound (h : Transport A C X Y) :
    ∀ᵐ x, cost (strain X x) ≤ 2*deficit X Y x := by
  filter_upwards [h.lx.ae_differentiableAt (μ:=volume),h.ly.ae_differentiableAt (μ:=volume)]
    with x hx hy
  have hx' : ‖fderiv ℝ X x‖ ≤ 2 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=x) h.lx
  have hy' : ‖fderiv ℝ Y x‖ ≤ 2 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=x) h.ly
  exact det_cost (det_hs hx' hy' (derivative_sum h.sum hx hy) (h.symm x hx))

theorem Transport.cost_integral (h : Transport A C X Y) :
    IntegrableOn (fun x => cost (strain X x)) C ∧
      (∫ x in C, cost (strain X x)) ≤ 2*(volume.real C-1) := by
  have hb := ae_restrict_of_ae (s:=C) h.cost_bound
  have hi := h.loss_int.integrable.const_mul 2
  have hj : IntegrableOn (fun x => cost (strain X x)) C := by
    refine hi.mono' (cost_cont.measurable.comp (strain_meas X)).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    rwa [Real.norm_of_nonneg (cost_nonneg _)]
  refine ⟨hj,(integral_mono_ae hj hi hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.loss_bound (by norm_num)

end Planar.LV

