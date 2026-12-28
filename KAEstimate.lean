import KAMap
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KA

variable {F G : ℝ → ℝ} {t : ℝ}

theorem avg_integrable (hF : Integrable F μ) (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun p : ℝ × ℝ => F ((1-t)*p.1+t*p.2)) π₂ :=
  ((hF.smul_measure ENNReal.ofReal_ne_top).mono_measure (map_bound ht)).comp_measurable
    (blend_measurable _)

theorem avg_integral_map (hF : Integrable F μ) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ p, F ((1-t)*p.1+t*p.2) ∂π₂) = ∫ x, F x ∂π₂.map (blend t) :=
  (integral_map (blend_measurable _).aemeasurable
    ((hF.smul_measure ENNReal.ofReal_ne_top).mono_measure (map_bound ht)).1).symm

theorem avg_reflect (hF : Integrable F μ) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ p, F ((1-(1-t))*p.1+(1-t)*p.2) ∂π₂) =
    ∫ p, F ((1-t)*p.1+t*p.2) ∂π₂ := by
  rw [avg_integral_map hF (show 1-t ∈ Icc (0:ℝ) 1 from
      ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩),map_swap,avg_integral_map hF ht]

theorem avg_integral_zero (hF : Integrable F μ) :
    (∫ p, F ((1-(0:ℝ))*p.1+0*p.2) ∂π₂) = ∫ x, F x ∂μ := by
  rw [avg_integral_map hF (left_mem_Icc.mpr zero_le_one),
    show blend 0 = Prod.fst by ext p; simp [blend],
    π₂,Measure.map_fst_prod,measure_univ,one_smul]

theorem avg_integral_one (hF : Integrable F μ) :
    (∫ p, F ((1-(1:ℝ))*p.1+1*p.2) ∂π₂) = ∫ x, F x ∂μ := by
  rw [avg_integral_map hF (right_mem_Icc.mpr zero_le_one),
    show blend 1 = Prod.snd by ext p; simp [blend],
    π₂,Measure.map_snd_prod,measure_univ,one_smul]

theorem avg_fst (hF : Integrable F μ) :
    (∫ p, F p.1 ∂π₂) = ∫ x, F x ∂μ := by simpa using avg_integral_zero hF

theorem avg_snd (hF : Integrable F μ) :
    (∫ p, F p.2 ∂π₂) = ∫ x, F x ∂μ := by simpa using avg_integral_one hF

theorem unit_nn (h₀ : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ F x) : 0 ≤ᵐ[μ] F :=
  in_unit.mono h₀

theorem avg_le_inv_ae (hF : Integrable F μ) (h₀ : 0 ≤ᵐ[μ] F) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ p, F ((1-t)*p.1+t*p.2) ∂π₂) ≤ (max t (1-t))⁻¹ * ∫ x, F x ∂μ := by
  rw [avg_integral_map hF ht]
  refine (integral_mono_measure (map_bound ht) (Measure.ae_smul_measure h₀ _)
    (hF.smul_measure ENNReal.ofReal_ne_top)).trans_eq ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal
    (inv_nonneg.mpr (le_max_of_le_left ht.1)),smul_eq_mul]

theorem avg_le_inv (hF : Integrable F μ) (h₀ : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ F x)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ p, F ((1-t)*p.1+t*p.2) ∂π₂) ≤ (max t (1-t))⁻¹ * ∫ x, F x ∂μ :=
  avg_le_inv_ae hF (unit_nn h₀) ht

theorem avg_le_two (hF : Integrable F μ) (h₀ : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ F x)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ p, F ((1-t)*p.1+t*p.2) ∂π₂) ≤ 2 * ∫ x, F x ∂μ := by
  refine (avg_le_inv hF h₀ ht).trans (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg_of_ae (unit_nn h₀)))
  have h : 1 ≤ 2*max t (1-t) := by linarith [le_max_left t (1-t),le_max_right t (1-t)]
  rw [← one_div]
  exact (div_le_iff₀ (by linarith : 0 < max t (1-t))).mpr h

theorem avg_le_small (hF : Integrable F μ) (h₀ : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ F x)
    (ht : t ∈ Icc (0:ℝ) 1) (hs : t ≤ 1/2) :
    (∫ p, F ((1-t)*p.1+t*p.2) ∂π₂) ≤ (1+2*t) * ∫ x, F x ∂μ := by
  refine (avg_le_inv hF h₀ ht).trans (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg_of_ae (unit_nn h₀)))
  rw [max_eq_right (by linarith : t ≤ 1-t),← one_div,
    div_le_iff₀ (by linarith : 0 < 1-t)]
  nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hs)]

theorem avg_le_end (hF : Integrable F μ) (h₀ : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ F x)
    (ht : t ∈ Icc (0:ℝ) 1) (hs : 1-t ≤ 1/2) :
    (∫ p, F ((1-t)*p.1+t*p.2) ∂π₂) ≤ (1+2*(1-t)) * ∫ x, F x ∂μ := by
  rw [← avg_reflect hF ht]
  exact avg_le_small hF h₀ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩ hs

end Planar.KA

