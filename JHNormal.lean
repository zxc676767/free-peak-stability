import JHHalf
import JHLimit
import QECond

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.JH
open QC
variable {n : ℕ} {a b x y z t u v c L : ℝ}

def α := Real.sqrt (2/Real.pi)
theorem α_pos : 0 < α := by unfold α;positivity
theorem α_sq : α^2 = 2/Real.pi := Real.sq_sqrt (by positivity)
theorem α_eq : α = 2/TG.K := by rw [α,← K_identity];ring
theorem half_nn : ∀ᵐ y ∂half, y ≤ 0 := by
  rw [half,ae_map_iff (by fun_prop) measurableSet_Iic]
  exact Eventually.of_forall (fun y => neg_nonpos.mpr (abs_nonneg y))

def sum (u v : ℝ) (ω : ℝ × ℝ) := v*(ω.1 + α) + u*ω.2

theorem sum_meas (u v : ℝ) : Measurable (sum u v) := by
  unfold sum
  fun_prop

def limitLaw (u v : ℝ) : Measure ℝ := (half.prod QE.normal).map (sum u v)

instance limit_prob (u v : ℝ) : IsProbabilityMeasure (limitLaw u v) :=
  isProbabilityMeasure_map (sum_meas u v).aemeasurable

theorem limit_cdf (hu : 0 < u) (v t : ℝ) :
    (limitLaw u v).real (Iic t) = ∫ y, QC.Phi ((t-v*(y+α))/u) ∂half := by
  let F := fun y => QC.Phi ((t-v*(y+α))/u)
  have hf : Integrable F half := by
    have hm : Continuous F := QS.Phi_cont.comp
      (show Continuous (fun y => (t-v*(y+α))/u) by fun_prop)
    exact (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => QE.norm_Phi _)
  rw [limitLaw,Measure.real,Measure.map_apply (sum_meas u v) measurableSet_Iic]
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have h := QE.conditional_error (ν:=QE.normal) (sum_meas u v (measurableSet_Iic (a:=t))) hf
    (integrable_const (0:ℝ))
  rw [integral_zero] at h
  apply h
  intro y
  have he : Prod.mk y ⁻¹' (sum u v ⁻¹' Iic t) = Iic ((t-v*(y+α))/u) := by
    ext x
    simp only [preimage,mem_setOf_eq,mem_Iic,sum,le_div_iff₀ hu]
    constructor <;> intro h' <;> linarith
  rw [he,QE.normal_cdf]
  simp [F]

theorem gap (hu : u ∈ Ioo 0 1) (hv : 0 < v) : ∃ t, Phi t < (limitLaw u v).real (Iic t) := by
  let t := (v*α+1)/(1-u)
  let F := fun y => Phi ((t-v*(y+α))/u)
  have hc : Continuous F :=
    QS.Phi_cont.comp (show Continuous (fun y => (t-v*(y+α))/u)
      by fun_prop)
  have hi : Integrable F half := (integrable_const (1:ℝ)).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun _ => QE.norm_Phi _)
  have he : t*(1-u) = v*α+1 := div_mul_cancel₀ _ (sub_pos.mpr hu.2).ne'
  have hx : ∀ᵐ y ∂half, 0 < F y - Phi t := by
    filter_upwards [half_nn] with y hy
    apply sub_pos.mpr
    apply QS.Phi_inc
    rw [lt_div_iff₀ hu.1]
    nlinarith only [he,mul_nonpos_of_nonneg_of_nonpos hv.le hy]
  have hpos : 0 < ∫ y, F y - Phi t ∂half := by
    apply (integral_pos_iff_support_of_nonneg_ae (hx.mono fun _ h => h.le)
      (hi.sub (integrable_const _))).mpr
    have hfull : Function.support (fun y => F y - Phi t) =ᵐ[half] univ := by
      filter_upwards [hx] with y hy
      exact propext ⟨fun _ => mem_univ y,fun _ => hy.ne'⟩
    rw [measure_congr hfull,measure_univ]
    exact zero_lt_one
  rw [integral_sub hi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at hpos
  exact ⟨t,by rw [limit_cdf hu.1];exact sub_pos.mp hpos⟩

end Planar.JH
