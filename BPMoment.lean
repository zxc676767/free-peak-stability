import BPArc
import BPRefMoment

/-! Finite moments for every arc via domination by the two endpoint profiles. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

theorem moment_int (h : Arc s F) (hs : 0 < 1+(n:ℝ)*s) (hk : k ≤ 2) :
    IntegrableOn (fun y => Real.exp (-y)*(F y)^n*y^k) (Ioi (0:ℝ)) := by
  have hm : AEMeasurable F (volume.restrict (Ioi (0:ℝ))) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioi h.mono
  have hp := h.pos 1 zero_lt_one
  have ht := T_pos s zero_lt_one
  have hi := ((unit_integrable k).const_mul ((F 1)^n)).add
    ((ref_int hs hk).const_mul ((F 1 / T s 1)^n))
  refine hi.mono' (((measurable_id.neg.exp.aemeasurable.mul (hm.pow_const n)).mul
    (measurable_id.pow_const k).aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
  have hy' : 0 < y := hy
  have h₁ := h.pos y hy'
  have h₂ := T_pos s hy'
  have hE := Real.exp_pos (-y)
  simp only [Pi.add_apply,Real.norm_of_nonneg
    (show 0 ≤ Real.exp (-y)*(F y)^n*y^k by positivity)]
  rcases le_total y 1 with hl|hl
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have he := pow_le_pow_left₀ h₁.le (h.mono hy (mem_Ioi.mpr zero_lt_one) hl) n
    calc
      _ ≤ Real.exp (-y)*(F 1)^n*y^k := by gcongr
      _ = _ := by ring
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have he : F y ≤ F 1 / T s 1 * T s y := by
      rcases hl.eq_or_lt with rfl|hlt
      · rw [div_mul_cancel₀ _ ht.ne']
      rw [div_mul_eq_mul_div,le_div_iff₀ ht]
      linarith only [h.ratio 1 y zero_lt_one hlt]
    calc
      _ ≤ Real.exp (-y)*(F 1 / T s 1 * T s y)^n*y^k := by gcongr
      _ = _ := by rw [mul_pow]; ring

theorem mass_pos (h : Arc s F) (hs : 0 < 1+(n:ℝ)*s) : 0 < moment n F 0 := by
  have he (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) : 0 < Real.exp (-y)*(F y)^n*y^0 := by
    rw [pow_zero,mul_one]
    exact mul_pos (Real.exp_pos _) (pow_pos (h.pos y hy) _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => (he y hy).le)
    (moment_int h hs (by norm_num : 0 ≤ 2))).mpr ?_
  exact (Measure.measure_Ioi_pos volume (0:ℝ)).trans_le (measure_mono
    (fun y hy => ⟨(he y hy).ne',hy⟩))

theorem moment_scale (n : ℕ) (F : ℝ → ℝ) (k : ℕ) (c : ℝ) :
    moment n (fun y => c*F y) k = c^n * moment n F k := by
  rw [moment,moment,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  dsimp only
  rw [mul_pow]
  ring

theorem avg_scale (n : ℕ) (F : ℝ → ℝ) (hc : 0 < c) :
    avg n (fun y => c*F y) = avg n F := by
  rw [avg,avg,moment_scale,moment_scale,mul_div_mul_left _ _ (pow_pos hc n).ne']

theorem var_scale (n : ℕ) (F : ℝ → ℝ) (hc : 0 < c) :
    var n (fun y => c*F y) = var n F := by
  rw [var,var,moment_scale,moment_scale,mul_div_mul_left _ _ (pow_pos hc n).ne',
    avg_scale _ F hc]

end Planar.BP

