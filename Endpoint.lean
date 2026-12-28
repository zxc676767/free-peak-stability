import Transform

/-! At fixed r, one probability law on the endpoints attains the
determinant formula simultaneously at all positive exponents. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar
open Delta

def endpointLaw (r : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-r) • Measure.dirac 0 + ENNReal.ofReal r • Measure.dirac 1

variable {r : ℝ}

theorem endpoint_prob (hr : r ∈ Icc (0:ℝ) 1) :
    IsProbabilityMeasure (endpointLaw r) := by
  constructor
  simp [endpointLaw, ← ENNReal.ofReal_add (sub_nonneg.mpr hr.2) hr.1]

theorem endpoint_ae (r : ℝ) : ∀ᵐ x ∂endpointLaw r, x = 0 ∨ x = 1 := by
  unfold endpointLaw
  rw [ae_add_measure_iff]
  constructor <;> apply Measure.ae_smul_measure <;> simp [ae_dirac_eq]

theorem endpoint_support (r : ℝ) : ∀ᵐ x ∂endpointLaw r, x ∈ Icc (0:ℝ) 1 := by
  filter_upwards [endpoint_ae r] with x hx
  rcases hx with h|h <;> simp [h]

theorem endpoint_cdf (hr : r ∈ Icc (0:ℝ) 1) :
    ∀ t ∈ Ioo (0:ℝ) 1, cdfL (endpointLaw r) t = 1-r := by
  intro t ht
  simp [cdfL, Measure.real, endpointLaw, Set.indicator_apply, ht.1,
    not_lt.mpr ht.2.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hr.2)]

theorem endpoint_eq (hr : r ∈ Icc (0:ℝ) 1) {q : ℝ} (hq : 0 < q) :
    momR (endpointLaw r) q = r ∧ transform (endpointLaw r) q = U q r ∧
    detAt (transform (endpointLaw r)) q = sharpR q r := by
  letI := endpoint_prob hr
  have hR := layer_R (endpoint_support r) (by norm_num : (0:ℝ) < 1)
  rw [rho_congr (g := fun _ => (1-r)*1) 1 (by simpa using endpoint_cdf hr),
    rho_mul, rho_one (by norm_num)] at hR
  have h1 : momR (endpointLaw r) 1 = r := by linarith
  obtain ⟨h,h'⟩ := endpoints_fixed (endpoint_support r) (endpoint_ae r) hq
  have hd := endpoints_det (endpoint_support r) (endpoint_ae r) hq
  rw [h1] at h h'
  rw [h] at hd
  exact ⟨h,h',hd⟩

theorem endpoint_exists (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) ∧
      (∀ᵐ x ∂μ, x = 0 ∨ x = 1) ∧ (∀ t ∈ Ioo (0:ℝ) 1, cdfL μ t = 1-r) ∧
      ∀ q : ℝ, 0 < q → momR μ q = r ∧ transform μ q = U q r ∧
        detAt (transform μ) q = sharpR q r :=
  ⟨endpointLaw r, endpoint_prob hr, endpoint_support r, endpoint_ae r,
   endpoint_cdf hr, fun _ hq => endpoint_eq hr hq⟩

end Planar

