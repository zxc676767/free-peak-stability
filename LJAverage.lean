import LJMap
import LJPowers
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.LJ
open Dimension
variable {n : ℕ} {t : ℝ}
variable {S : Base n} {F G W H D : Space n → ℝ}
theorem avg_integrable (hF : Integrable F (μ S)) (ht : t ∈ KD.I) :
    Integrable (fun p : Space n × Space n => F ((1-t) • p.1+t • p.2)) (π₂ S) :=
  ((hF.smul_measure ENNReal.ofReal_ne_top).mono_measure (map_bound (S:=S) ht)).comp_measurable
    (blend_measurable _)

theorem avg_integral_map (hF : Integrable F (μ S)) (ht : t ∈ KD.I) :
    (∫ p, F ((1-t) • p.1+t • p.2) ∂π₂ S) = ∫ x, F x ∂(π₂ S).map (blend t) :=
  (integral_map (blend_measurable _).aemeasurable
    ((hF.smul_measure ENNReal.ofReal_ne_top).mono_measure (map_bound (S:=S) ht)).1).symm

theorem avg_reflect (hF : Integrable F (μ S)) (ht : t ∈ KD.I) :
    (∫ p, F ((1-(1-t)) • p.1+(1-t) • p.2) ∂π₂ S) =
    ∫ p, F ((1-t) • p.1+t • p.2) ∂π₂ S := by
  rw [avg_integral_map hF (show 1-t ∈ KD.I from
      ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩),map_swap,avg_integral_map hF ht]

theorem avg_integral_zero (hF : Integrable F (μ S)) :
    (∫ p, F ((1-(0:ℝ)) • p.1+(0:ℝ) • p.2) ∂π₂ S) = ∫ x, F x ∂μ S := by
  rw [avg_integral_map hF (left_mem_Icc.mpr zero_le_one),
    show blend (n:=n) 0 = Prod.fst by funext p; simp [blend],
    π₂,Measure.map_fst_prod,measure_univ,one_smul]

theorem avg_integral_one (hF : Integrable F (μ S)) :
    (∫ p, F ((1-(1:ℝ)) • p.1+(1:ℝ) • p.2) ∂π₂ S) = ∫ x, F x ∂μ S := by
  rw [avg_integral_map hF (right_mem_Icc.mpr zero_le_one),
    show blend (n:=n) 1 = Prod.snd by funext p; simp [blend],
    π₂,Measure.map_snd_prod,measure_univ,one_smul]

theorem avg_fst (hF : Integrable F (μ S)) :
    (∫ p, F p.1 ∂π₂ S) = ∫ x, F x ∂μ S := by simpa using avg_integral_zero hF

theorem avg_snd (hF : Integrable F (μ S)) :
    (∫ p, F p.2 ∂π₂ S) = ∫ x, F x ∂μ S := by simpa using avg_integral_one hF

theorem unit_nn (h₀ : ∀ x ∈ S.carrier, 0 ≤ F x) : 0 ≤ᵐ[μ S] F :=
  (on_base S).mono h₀

theorem avg_le_inv_ae (hF : Integrable F (μ S)) (h₀ : 0 ≤ᵐ[μ S] F) (ht : t ∈ KD.I) :
    (∫ p, F ((1-t) • p.1+t • p.2) ∂π₂ S) ≤ ((max t (1-t))^n)⁻¹ * ∫ x, F x ∂μ S := by
  rw [avg_integral_map hF ht]
  refine (integral_mono_measure (map_bound (S:=S) ht) (Measure.ae_smul_measure h₀ _)
    (hF.smul_measure ENNReal.ofReal_ne_top)).trans_eq ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal
    (inv_nonneg.mpr (pow_nonneg (le_max_of_le_left ht.1) _)),smul_eq_mul]

theorem avg_le_inv (hF : Integrable F (μ S)) (h₀ : ∀ x ∈ S.carrier, 0 ≤ F x)
    (ht : t ∈ KD.I) :
    (∫ p, F ((1-t) • p.1+t • p.2) ∂π₂ S) ≤ ((max t (1-t))^n)⁻¹ * ∫ x, F x ∂μ S :=
  avg_le_inv_ae hF (unit_nn h₀) ht

theorem avg_le_two (hF : Integrable F (μ S)) (h₀ : ∀ x ∈ S.carrier, 0 ≤ F x)
    (ht : t ∈ KD.I) :
    (∫ p, F ((1-t) • p.1+t • p.2) ∂π₂ S) ≤ 2^n * ∫ x, F x ∂μ S := by
  refine (avg_le_inv hF h₀ ht).trans (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg_of_ae (unit_nn h₀)))
  exact any_factor t n

theorem avg_le_small (hF : Integrable F (μ S)) (h₀ : ∀ x ∈ S.carrier, 0 ≤ F x)
    (ht : t ∈ KD.I) (hs : t ≤ 1/2) :
    (∫ p, F ((1-t) • p.1+t • p.2) ∂π₂ S) ≤ (1+2*2^n*t) * ∫ x, F x ∂μ S := by
  refine (avg_le_inv hF h₀ ht).trans (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg_of_ae (unit_nn h₀)))
  rw [max_eq_right (by linarith : t ≤ 1-t)]
  exact left_factor ht.1 hs n

theorem avg_le_end (hF : Integrable F (μ S)) (h₀ : ∀ x ∈ S.carrier, 0 ≤ F x)
    (ht : t ∈ KD.I) (hs : 1-t ≤ 1/2) :
    (∫ p, F ((1-t) • p.1+t • p.2) ∂π₂ S) ≤ (1+2*2^n*(1-t)) * ∫ x, F x ∂μ S := by
  rw [← avg_reflect hF ht]
  exact avg_le_small hF h₀ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩ hs

end Planar.LJ
