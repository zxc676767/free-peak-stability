import DensityLift

/-! An explicit failure of log-concavity as a proposition about the
functional of the normalized density on its actual domain. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Geometry
variable {n : ℕ} {s α : ℝ}

theorem dimension_X (hn : 3 ≤ n) : Module.finrank ℝ (X n) = n := by
  rw [Module.finrank_prod]
  simp only [E,finrank_euclideanSpace_fin,Module.finrank_pi,Fintype.card_fin]
  omega

theorem functional_pos (hn : 3 ≤ n) (hs : 0 < s) (ha : α < 1+s) :
    0 < functional n s α := by
  rw [functional_eq hn hs ha,Lift.normalized_eq hn V hs ha]
  have := V_pos
  exact Cubic.scaled_pos (by positivity) (Lift.normalization_pos hn V_pos hs) hs ha

theorem not_log_concave (hn : 3 ≤ n) (hs : 0 < s) {S : Set ℝ}
    (hS : Ioo 1 (1+s) ⊆ S) :
    ¬ ConcaveOn ℝ S (fun a => Real.log (functional n s a)) := by
  intro h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Cubic.alpha_points hs
  have hA := functional_pos hn hs h₄
  have hB := functional_pos hn hs (h₂.trans (h₃.trans h₄))
  have hC := functional_pos hn hs (h₃.trans h₄)
  have hlog := Real.log_lt_log (pow_pos hC 2) (functional_midpoint hn hs)
  rw [Real.log_pow,Real.log_mul hA.ne' hB.ne'] at hlog
  have hmid := h.2 (hS ⟨h₁.trans (h₂.trans h₃),h₄⟩) (hS ⟨h₁,h₂.trans (h₃.trans h₄)⟩)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show 1/2*(1-s*(-39/40)) + 1/2*(1-s*(-37/40)) = 1-s*(-38/40) by ring] at hmid
  rw [Nat.cast_ofNat] at hlog
  linarith only [hlog,hmid]

theorem higher_failure (hn : 3 ≤ n) (hs : 0 < s) :
    Module.finrank ℝ (X n) = n ∧
    (∀ y, 0 ≤ density n s y) ∧ Integrable (density n s) ∧ (∫ y, density n s y) = 1 ∧
    Continuous (density n s) ∧ HasCompactSupport (density n s) ∧
    (∀ y, density n s (-y) = density n s y) ∧
    ConcaveOn ℝ {y | 0 < density n s y} (fun y => density n s y ^ s) ∧
    (∀ a < 1+s, 0 < functional n s a) ∧
    (¬ ConcaveOn ℝ (Iio (1+s)) (fun a => Real.log (functional n s a))) ∧
    (∀ a ∈ Ico (1+19*s/20) (1+s),
      0 < deriv (deriv (fun t => Real.log (functional n s t))) a) :=
  ⟨dimension_X hn,density_nonneg hn hs,density_integrable n hs,density_integral hn hs,
    density_continuous n hs,density_compact n hs,density_neg n s,density_s_concave hn hs,
    fun _ ha => functional_pos hn hs ha,not_log_concave hn hs (fun _ ha => ha.2),
    fun _ ha => functional_curvature hn hs ha.1 ha.2⟩

end Planar.Geometry
