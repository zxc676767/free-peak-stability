import ICXResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICX
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p : Space n}
  {F G : Dir n → ℝ} {D : Dual n → ℝ} {ε : ℝ}

open IBF

theorem radial_pos (hk : PR.Solid K) (hz : 0∈interior K) (ω : Dir n) :
    0 < OP.power K ω := pow_pos (ray hk hz (dir_nz ω)).1 _

theorem radial_cont (hk : PR.Solid K) (hz : 0∈interior K) :
    Continuous (OP.power K) := by
  have h := (LD.rep_cont (prof hk hz)).pow n
  change Continuous (fun ω : Dir n => ((gauge (center K 0) ω.1)⁻¹)^n) at h
  rw [center_id] at h
  exact h

theorem mul_continuous {μ : Measure (Dir n)} (hi : Integrable F μ) (hg : Continuous G) :
    Integrable (fun ω => G ω * F ω) μ := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact hi.bdd_mul hg.aestronglyMeasurable ⟨M,fun ω => hM ω (mem_univ _)⟩

theorem weight_int_iff (hk : PR.Solid K) (hz : 0∈interior K) :
    Integrable F (weight K) ↔ Integrable F (σ n) := by
  rw [IBF.weight,integrable_withDensity_iff_integrable_smul'
    (radial_cont hk hz).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (radial_pos hk hz _).le,smul_eq_mul]
  refine ⟨fun h => ?_,fun h => mul_continuous h (radial_cont hk hz)⟩
  have ht := mul_continuous h ((radial_cont hk hz).inv₀ fun ω => (radial_pos hk hz ω).ne')
  refine ht.congr (Eventually.of_forall fun ω => ?_)
  exact inv_mul_cancel_left₀ (radial_pos hk hz ω).ne' _

theorem weight_integral (hk : PR.Solid K) (hz : 0∈interior K) (F : Dir n → ℝ) :
    (∫ ω, F ω ∂weight K) = ∫ ω, OP.power K ω * F ω ∂σ n := by
  rw [IBF.weight,integral_withDensity_eq_integral_toReal_smul
    (radial_cont hk hz).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (radial_pos hk hz _).le,smul_eq_mul]

theorem weight_control (hk : PR.Solid K) (hz : 0∈interior K) :
    ∃ M>0, ∀ G : Dir n → ℝ, Integrable G (σ n) →
      (∫ ω, |G ω| ∂weight K) ≤ M * ∫ ω, |G ω| ∂σ n := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn (radial_cont hk hz).continuousOn
  refine ⟨|M|+1,by positivity,fun G hG => ?_⟩
  rw [weight_integral hk hz,←integral_const_mul]
  refine integral_mono (mul_continuous hG.abs (radial_cont hk hz))
    (hG.abs.const_mul _) (fun ω => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have h := hM ω (mem_univ _)
  rw [Real.norm_eq_abs,abs_of_pos (radial_pos hk hz ω)] at h
  exact h.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

end Planar.ICX
