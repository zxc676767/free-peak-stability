import HDGamma

/-! Rate-one gamma laws of integer shape and normalized restrictions.
All restrictions use the actual mass of the event. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.HR
open HD
variable {n : ℕ} {a c : ℝ}

def kernelLaw (n : ℕ) (A : Set ℝ) (b : ℝ) : Measure ℝ :=
  (volume.restrict A).withDensity (fun t => ENNReal.ofReal (w n t / b))

/-- Gamma(n+1,1), with density exp(-x) x^n / n! on the positive half-line. -/
def gammaSucc (n : ℕ) := kernelLaw n (Ioi 0) (n.factorial:ℝ)

def given (μ : Measure ℝ) (A : Set ℝ) := (μ A)⁻¹ • μ.restrict A

theorem kernel_total (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) (h : A ⊆ Ioi 0)
    {b : ℝ} (hb : 0 < b) :
    kernelLaw n A b univ = ENNReal.ofReal ((∫ t in A, w n t) / b) := by
  rw [kernelLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← integral_div,← ofReal_integral_eq_lintegral_ofReal
      (((w_int n).mono_set h : Integrable (w n) (volume.restrict A)).div_const b)]
  filter_upwards [ae_restrict_mem (μ:=volume) hA] with t ht
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_of_lt (h ht)) _)) hb.le

instance gamma_prob (n : ℕ) : IsProbabilityMeasure (gammaSucc n) := by
  constructor
  rw [gammaSucc,kernel_total n measurableSet_Ioi (Subset.refl _) (by positivity),
    w_total,div_self (by positivity),ENNReal.ofReal_one]

theorem gamma_cond (n : ℕ) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (h : B ⊆ Ioi 0)
    (he : (A ∩ Ioi 0 : Set ℝ) =ᶠ[ae (volume : Measure ℝ)] B) (hp : 0 < ∫ t in B, w n t) :
    gammaSucc n A = ENNReal.ofReal ((∫ t in B, w n t) / (n.factorial:ℝ)) ∧
    given (gammaSucc n) A = kernelLaw n B (∫ t in B, w n t) := by
  have hr : (gammaSucc n).restrict A = kernelLaw n B (n.factorial:ℝ) := by
    rw [gammaSucc,kernelLaw,restrict_withDensity hA,Measure.restrict_restrict hA,
      Measure.restrict_congr_set he]
    rfl
  have hm : gammaSucc n A = ENNReal.ofReal ((∫ t in B, w n t) / (n.factorial:ℝ)) := by
    rw [← Measure.restrict_apply_univ,hr,kernel_total n hB h (by positivity)]
  refine ⟨hm,?_⟩
  have hm' : Measurable (fun t => ENNReal.ofReal (w n t / (n.factorial:ℝ))) :=
    ((w_cont n).measurable.div_const _).ennreal_ofReal
  rw [given,hm,hr,kernelLaw,← withDensity_smul _ hm',kernelLaw]
  apply withDensity_congr_ae
  filter_upwards with t
  rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

theorem gamma_low (n : ℕ) (ha : 0 < a) :
    gammaSucc n (Iic a) = ENNReal.ofReal (HD.F (n+1) a) ∧
    given (gammaSucc n) (Iic a) = kernelLaw n (Ioc 0 a) (HD.G n a) := by
  rw [HD.F,Nat.add_sub_cancel]
  exact gamma_cond n measurableSet_Iic measurableSet_Ioc Ioc_subset_Ioi_self
    (by rw [Iic_inter_Ioi]) (G_pos n ha)

theorem gamma_high (n : ℕ) (hc : 0 < c) :
    gammaSucc n (Ici c) = ENNReal.ofReal (H n c / (n.factorial:ℝ)) ∧
    given (gammaSucc n) (Ici c) = kernelLaw n (Ioi c) (H n c) := by
  apply gamma_cond n measurableSet_Ici measurableSet_Ioi (Ioi_subset_Ioi hc.le) _ (H_pos n hc)
  rw [inter_eq_left.mpr (show Ici c ⊆ Ioi (0:ℝ) from fun _ hx => hc.trans_le hx)]
  exact Ioi_ae_eq_Ici.symm

end Planar.HR
