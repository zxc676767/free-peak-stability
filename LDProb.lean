import LBBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {s t c d u r : ℝ}

theorem J1_pos (hs : 0<1+2*s) : 0 < FG.J 1 s 0 :=
  FG.J_pos (by norm_num;linarith)
theorem J2_pos (hs : 0<1+2*s) : 0 < FG.J 2 s 0 :=
  FG.J_pos (by norm_num;linarith)

theorem pdf_meas (s : ℝ) : Measurable (pdf s) :=
  ((measurable_id.neg.exp.mul (T_continuous s).measurable).div_const _)

theorem pdf_nn (s : ℝ) (ht : 0<t) : 0 ≤ pdf s t := by
  have hJ : 0 ≤ FG.J 1 s 0 := setIntegral_nonneg measurableSet_Ioi fun x hx => by
    have := T_pos s (show 0 < x from hx)
    positivity
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (T_pos s ht).le) hJ

theorem pdf_mass (hs : 0<1+2*s) : (∫ t, pdf s t ∂pos) = 1 := by
  unfold pdf
  rw [integral_div]
  apply (div_eq_iff (J1_pos hs).ne').mpr
  simp [FG.J,BP.moment, pos,JW.pos]

theorem pdf_int (hs : 0<1+2*s) : Integrable (pdf s) pos := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans (pdf_mass hs))

theorem pdf_T_mass (s : ℝ) :
    (∫ t, pdf s t * T s t ∂pos) = FG.J 2 s 0 / FG.J 1 s 0 := by
  unfold pdf
  simp only [div_mul_eq_mul_div, integral_div]
  simp [FG.J,BP.moment,pos,JW.pos,sq,mul_assoc]

theorem pdf_T_int (hs : 0<1+2*s) : Integrable (fun t => pdf s t * T s t) pos := by
  by_contra h
  exact (div_pos (J2_pos hs) (J1_pos hs)).ne
    ((integral_undef h).symm.trans (pdf_T_mass s))

def ν (s : ℝ) := pos.withDensity (fun t => ENNReal.ofReal (pdf s t))

theorem ν_prob (hs : 0<1+2*s) : IsProbabilityMeasure (ν s) := by
  constructor
  rw [ν,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (pdf_int hs) ?_,pdf_mass hs,ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using pdf_nn s hx

theorem unit_prob : IsProbabilityMeasure unit := by
  constructor
  simp [unit,JW.unit]

attribute [local instance] unit_prob

theorem ν_integrable {f : ℝ → ℝ} :
    Integrable f (ν s) ↔ Integrable (fun t => pdf s t * f t) pos := by
  rw [ν,integrable_withDensity_iff_integrable_smul' (pdf_meas s).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  simp only [ENNReal.toReal_ofReal (pdf_nn s ht),smul_eq_mul]

theorem ν_integral (f : ℝ → ℝ) :
    (∫ t, f t ∂ν s) = ∫ t, pdf s t * f t ∂pos := by
  rw [ν,integral_withDensity_eq_integral_toReal_smul (pdf_meas s).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  simp only [ENNReal.toReal_ofReal (pdf_nn s ht),smul_eq_mul]

theorem T_int (hs : 0<1+2*s) : Integrable (T s) (ν s) :=
  ν_integrable.mpr (pdf_T_int hs)

theorem charge_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℝ) {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => charge c (f x)) μ :=
  hf.abs.sub (hf.const_mul c)

theorem fee_eq (s c d l : ℝ) :
    fee s c d l = ∫ t, charge c (d-l*T s t) ∂ν s := by
  rw [ν_integral]
  simp only [fee,mul_comm l]

theorem fee_int (hs : 0<1+2*s) (c d l : ℝ) :
    Integrable (fun t => pdf s t * charge c (d-T s t*l)) pos := by
  letI := ν_prob hs
  exact ν_integrable.mp (charge_int c ((integrable_const d).sub ((T_int hs).mul_const l)))

theorem full_int (hs : 0<1+2*s) (c d : ℝ)
    {l : ℝ → ℝ} (hl : Integrable l unit) :
    Integrable (fun z : ℝ × ℝ => charge c (d-l z.1*T s z.2)) (unit.prod (ν s)) := by
  letI := ν_prob hs
  exact charge_int c ((integrable_const d).sub (hl.mul_prod (T_int hs)))

theorem fee_ray_int (hs : 0<1+2*s) (c d : ℝ)
    {l : ℝ → ℝ} (hl : Integrable l unit) :
    Integrable (fun r => fee s c d (l r)) unit := by
  letI := ν_prob hs
  simp_rw [fee_eq]
  exact (full_int hs c d hl).integral_prod_left

theorem wall_eq (hs : 0<1+2*s) (c d : ℝ)
    {l : ℝ → ℝ} (hl : Integrable l unit) :
    (∫ r, fee s c d (l r) ∂unit) =
      ∫ z, charge c (d-l z.1*T s z.2) ∂unit.prod (ν s) := by
  letI := ν_prob hs
  rw [integral_prod _ (full_int hs c d hl)]
  simp_rw [fee_eq]

end Planar.LB

