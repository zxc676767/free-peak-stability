import Z8CGap
import Z8ARank
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8C
open ND Dimension JA
set_option maxHeartbeats 1200000
variable {n : ℕ} {f : Space n → ℝ} {a t C : ℝ}
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1
variable {X B : ℝ → ℝ} {u v p m b : ℝ}

def Xq (f : Space n → ℝ) (t u : ℝ) := quantile (Z8A.law f) u - t

theorem qmom (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f) (t : ℝ) :
    Integrable (Xq f t) unitM ∧ Integrable (fun u => Xq f t u^2) unitM ∧
    (∫ u,Xq f t u ∂unitM) = -t ∧
    (∫ u,Xq f t u^2 ∂unitM) = 1+(-t)^2 := by
  letI := hf.sampling_prob
  letI := Z8A.prob hf
  obtain ⟨i,j,_⟩ := hf.moments hn (by simp)
  have hz := Z8A.std_meas hf
  have im : Integrable (QC.standardized f) (sampling f) :=
    (i.sub (integrable_const (BL.mean f))).div_const _
  have isq : Integrable (fun x => QC.standardized f x ^ 2) (sampling f) := by
    simp only [QC.standardized,div_pow]
    exact (Ref.square_center i j (BL.mean f)).1.div_const _
  have h₁ : ∫ x,QC.standardized f x ∂sampling f = 0 := by
    simp only [QC.standardized,integral_div,integral_sub i (integrable_const _),
      integral_const,measureReal_univ_eq_one,one_smul,BL.mean,sub_self,zero_div]
  have h₂ : ∫ x,QC.standardized f x^2 ∂sampling f = 1 := by
    simp only [QC.standardized,div_pow, Real.sq_sqrt hv.le, integral_div]
    exact div_self hv.ne'
  let Q := quantile (Z8A.law f)
  have hm := quantile_mp (Z8A.law f)
  have iq : Integrable Q unitM :=
    (hm.integrable_comp measurable_id.aestronglyMeasurable).mpr
      ((integrable_map_measure measurable_id.aestronglyMeasurable hz.aemeasurable).mpr im)
  have iq₂ : Integrable (fun x => Q x ^ 2) unitM := by
    have h : Integrable (fun x => x^2) (Z8A.law f) :=
      (integrable_map_measure (by fun_prop) hz.aemeasurable).mpr isq
    exact (hm.integrable_comp (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^2) (Z8A.law f))).mpr h
  have hd (g : ℝ → ℝ) (hg : Measurable g) :
      (∫ u,g (Q u) ∂unitM) = ∫ x,g (QC.standardized f x) ∂sampling f := by
    rw [← integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable,hm.map_eq,
      Z8A.law,integral_map hz.aemeasurable hg.aestronglyMeasurable]
  have hq : ∫ u, Q u ∂unitM = 0 := (hd (fun x => x) measurable_id).trans h₁
  have hr : ∫ u, Q u^2 ∂unitM = 1 := (hd (fun x => x^2) (by fun_prop)).trans h₂
  refine ⟨iq.sub (integrable_const _),(Ref.square_center iq iq₂ t).1,?_,?_⟩
  · change (∫ u, Q u-t ∂unitM) = _
    rw [integral_sub iq (integrable_const _),hq,integral_const,measureReal_univ_eq_one,
      one_smul,zero_sub]
  exact (Ref.square_center iq iq₂ t).2.trans (by rw [hr,hq];ring)

theorem ordered_q (hf : Law 0 f) (hv : 0 < BL.variance f) (ha : 0 < a)
    (hp : Real.exp (-a) ≤ QC.cdf f t) :
    ordered (Xq f t) (cap a) := by
  intro u hu v hv' huv
  have h := Real.log_le_log hu.1 huv
  constructor
  · exact max_le_max (div_le_div_of_nonneg_right (add_le_add_right h a) ha.le) le_rfl
  rcases le_or_gt u (Real.exp (-a)) with he|he
  · have he₀ : cap a u = 0 := by
      unfold cap
      rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg
        (by linarith [(Real.log_le_iff_le_exp hu.1).mpr he]) ha.le)]
    rw [he₀,mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((Z8A.qle hf hu t).mpr (he.trans hp))) (cap_mem ha hv').1
  have hel : 0 ≤ Real.log u+a := by linarith [(Real.lt_log_iff_exp_lt hu.1).mpr he]
  have her : 0 ≤ Real.log v+a := by linarith
  have hr := Z8A.rank hf hv (Real.exp_pos _) hp he huv hv'.2
  rw [Real.log_exp] at hr
  simp only [Xq,cap,max_eq_left (div_nonneg hel ha.le),max_eq_left (div_nonneg her ha.le),
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ha.le
  linarith only [hr]

end Planar.Z8C