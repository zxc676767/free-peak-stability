import QYRadius
import QYSubstitution

/-! The ordinary mean, the second moment of the two-copy minimum,
and the power-distorted quantile integral under both constraints. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.QY
variable {q r H u t a c : ℝ} {f z D : ℝ → ℝ}

theorem Y_integrable (h : Radius D) (hq : 0 < q) :
    Integrable (Y D) (piLaw q) ∧ Integrable (fun t => (Y D t)^2) (piLaw q) := by
  letI := piLaw_prob q
  have niceI {g : ℝ → ℝ} (hg : Nice g) : Integrable g (piLaw q) := by
    obtain ⟨M,hM⟩ := hg.bdd
    apply (integrable_const M).mono' hg.meas.aestronglyMeasurable
    filter_upwards [piLaw_support hq] with t ht
    rw [Real.norm_eq_abs]
    exact hM t ht
  exact ⟨niceI (Y_nice h),niceI (Y_nice h).sq⟩

theorem EY (h : Radius D) (hp : Prescribed D q r H) (hq : 0 < q) :
    (∫ t, Y D t ∂piLaw q) = r-H := by
  obtain ⟨μ,hμ,_,he⟩ := h.law
  rw [piLaw_integral hq (Y_nice h).meas,pi_congr (g:=fun t => 1-cdfL μ t) q
    (fun _ ht => Y_cdf he ht),pi_sub hq nice_one (nice_cdfL _),piM_one hq,
    (hp.moments hq (nice_cdfL μ) he).2]
  ring

theorem EY_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : Radius D) (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, D t = 1-t*cdfL μ t) (hq : 0 < q) :
    (∫ t, (Y D t)^2 ∂piLaw q) = minMoment μ q := by
  rw [piLaw_integral hq (Y_nice h).sq.meas,layer_min hs hq]
  have e (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      (Y D t)^2 = 1 - (2*cdfL μ t - (cdfL μ t)^2) := by
    rw [Y_cdf he ht]
    ring
  have hi := nice_cdfL μ
  rw [pi_congr (g:=fun t => 1 - (2*cdfL μ t - (cdfL μ t)^2)) q e,
    pi_sub hq nice_one (((nice_const 2).mul hi).sub hi.sq),
    pi_sub hq ((nice_const 2).mul hi) hi.sq,piM_one hq,pi_mul]
  ring

def weighted (D : ℝ → ℝ) (q u : ℝ) :=
  (Compare.alpha q*u^(Compare.alpha q-1))*quantile ((piLaw q).map (Y D)) (1-u)

theorem distorted (h : Radius D) (hp : Prescribed D q r H) (hq : 0 < q) :
    Integrable (weighted D q) unitM ∧ (∫ u, weighted D q u ∂unitM) = r := by
  have hn : Nice (fun u => Y D (V q u)) :=
    nice_mem ((Y_nice h).meas.comp (V_meas q)) (fun u hu => Y_mem h (V_mem hq hu))
  have e : weighted D q =ᵐ[unitM]
      (fun u => (Compare.alpha q*u^(Compare.alpha q-1))*Y D (V q u)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    rw [weighted,quantile_radius h hq hu]
  refine ⟨(hn.ir (Compare.alpha_ok hq).1).congr e.symm,?_⟩
  rw [integral_congr_ae e,unitM,distortion_integral hq]
  obtain ⟨μ,hμ,_,he⟩ := h.law
  rw [rho_congr (g:=fun t => 1-cdfL μ t) q (fun _ ht => Y_cdf he ht)]
  have h₁ : rho q (fun t => 1-cdfL μ t) = rho q (fun _ => 1) - rho q (cdfL μ) := by
    simp only [rho,mul_sub]
    exact integral_sub (nice_one.ir hq) ((nice_cdfL μ).ir hq)
  rw [h₁,rho_one hq,(hp.moments hq (nice_cdfL μ) he).1]
  ring

end Planar.QY

