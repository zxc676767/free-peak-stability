import KADeviation
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KA

variable {F G : ℝ → ℝ} {t : ℝ}

theorem avg_add (hF : Integrable F μ) (hG : Integrable G μ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ p, F ((1-t)*p.1+t*p.2) + G ((1-t)*p.1+t*p.2) ∂π₂) =
      (∫ p, F ((1-t)*p.1+t*p.2) ∂π₂) + ∫ p, G ((1-t)*p.1+t*p.2) ∂π₂ :=
  integral_add (avg_integrable hF ht) (avg_integrable hG ht)

theorem avg_sub (hF : Integrable F μ) (hG : Integrable G μ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ p, F ((1-t)*p.1+t*p.2) - G ((1-t)*p.1+t*p.2) ∂π₂) =
      (∫ p, F ((1-t)*p.1+t*p.2) ∂π₂) - ∫ p, G ((1-t)*p.1+t*p.2) ∂π₂ :=
  integral_sub (avg_integrable hF ht) (avg_integrable hG ht)

theorem avg_linear (hF : Integrable F μ) (hG : Integrable G μ)
    (ht : t ∈ Icc (0:ℝ) 1) (a b : ℝ) :
    (∫ p, a*F ((1-t)*p.1+t*p.2)+b*G ((1-t)*p.1+t*p.2) ∂π₂) =
      a*(∫ p, F ((1-t)*p.1+t*p.2) ∂π₂)+b*(∫ p, G ((1-t)*p.1+t*p.2) ∂π₂) := by
  rw [integral_add ((avg_integrable hF ht).const_mul a)
      ((avg_integrable hG ht).const_mul b),
    integral_const_mul,integral_const_mul]

theorem endpoint_linear (hF : Integrable F μ) (hG : Integrable G μ)
    (a b : ℝ) :
    (∫ p, a*F p.1+b*G p.2 ∂π₂) = a*(∫ x, F x ∂μ)+b*(∫ x, G x ∂μ) := by
  rw [integral_add ((fst_integrable hF).const_mul a)
      ((snd_integrable hG).const_mul b),integral_const_mul,integral_const_mul,
    avg_fst hF,avg_snd hG]

theorem endpoint_mean (hF : Integrable F μ) (t : ℝ) :
    (∫ p, (1-t)*F p.1+t*F p.2 ∂π₂) = ∫ x, F x ∂μ := by
  rw [endpoint_linear hF hF]
  ring

variable {ι : Type*}

theorem avg_sum_integrable (s : Finset ι) (u c : ι → ℝ) (hF : Integrable F μ)
    (hu : ∀ i ∈ s, u i ∈ Icc (0:ℝ) 1) :
    Integrable (fun p : ℝ × ℝ => ∑ i ∈ s, c i*F ((1-u i)*p.1+u i*p.2)) π₂ :=
  integrable_finset_sum s fun i hi => (avg_integrable hF (hu i hi)).const_mul _

theorem avg_sum (s : Finset ι) (u c : ι → ℝ) (hF : Integrable F μ)
    (hu : ∀ i ∈ s, u i ∈ Icc (0:ℝ) 1) :
    (∫ p, ∑ i ∈ s, c i*F ((1-u i)*p.1+u i*p.2) ∂π₂) =
      ∑ i ∈ s, c i*(∫ p, F ((1-u i)*p.1+u i*p.2) ∂π₂) := by
  rw [integral_finset_sum s (fun i hi => (avg_integrable hF (hu i hi)).const_mul (c i))]
  simp only [integral_const_mul]

end Planar.KA

