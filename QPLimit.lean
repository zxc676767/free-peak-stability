import QPEnd
import QEConverge
import QEThird
import QIWeak

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


theorem convergence (h : Rate r β) {W : ℕ → Measure ℝ}
    (hw : ∀ j, EndLaw r β j (W j)) (t : ℝ) :
    Tendsto (fun j => (W j).real (Iic t)) atTop
      (𝓝 ((QE.limitLaw (u r β) (QB.v r β)).real (Iic t))) := by
  unfold EndLaw at hw
  choose P hp hi h₂ he using hw
  have ht : Tendsto (fun j => (∫ x, x^2 ∂P j)/(L r β j)^2) atTop (𝓝 0) := by
    simp_rw [h₂]
    exact h.B_limit
  rw [QE.limit_cdf h.u_mem.1]
  apply (QE.converge hp hi ht h.e_top h.L_top h.u_mem.1 h.u_limit h.v_limit t).congr'
  filter_upwards with j
  rw [he,map_measureReal_apply (QE.obs_cont _ _).measurable measurableSet_Iic]
  rfl

theorem limit_variance (h : Rate r β) : (QB.v r β)^2 / 18 + (u r β)^2 = 1 := by
  have hr : 0 < (r:ℝ)*β := lt_trans zero_lt_one h.lower
  have hu : 0 ≤ 1 - 1/(72*r*β) := sub_nonneg.mpr
    ((div_le_one (by linarith : 0 < 72*r*β)).mpr (by linarith [h.lower]))
  rw [QB.v,u,div_pow,mul_pow,Real.sq_sqrt hr.le,Real.sq_sqrt hu]
  have ha := h.pos
  have hb := h.r_pos
  field_simp
  ring

theorem weak (h : Rate r β) {W : ℕ → Measure ℝ} (hp : ∀ j, IsProbabilityMeasure (W j))
    (hw : ∀ j, EndLaw r β j (W j)) :
    Tendsto (fun j => asProb (W j) (hp j)) atTop
      (𝓝 (asProb (QE.limitLaw (u r β) (QB.v r β)) inferInstance)) :=
  weak_of_cdf hp _ (convergence h hw)

theorem persistent_gap (h : Rate r β) {W : ℕ → Measure ℝ}
    (hw : ∀ j, EndLaw r β j (W j)) :
    ∃ t δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, QC.Phi t + δ < (W j).real (Iic t) := by
  obtain ⟨t,ht⟩ := QE.gap h.u_mem h.v_pos
  have hy := convergence h hw t
  rw [QE.limit_cdf h.u_mem.1] at hy
  exact ⟨t,(QE.limit (u r β) (QB.v r β) t - QC.Phi t)/2,by linarith,
    hy.eventually (lt_mem_nhds (by linarith))⟩

end Planar.QP
