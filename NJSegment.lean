import NJLine
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

def energy (F : Space n → Space n) (x : Space n) := ‖fderiv ℝ F x‖^2

theorem energy_nonneg (F : Space n → Space n) (x : Space n) : 0 ≤ energy F x := sq_nonneg _

theorem energy_meas (F : Space n → Space n) : Measurable (energy F) :=
  (measurable_fderiv ℝ F).norm.pow_const _

theorem energy_bound (hF : LipschitzWith L F) (x : Space n) :
    energy F x ≤ (L:ℝ)^2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hF) _

theorem pull_int {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → Space n} (hg : Measurable g)
    (hF : LipschitzWith L F) : Integrable (fun x => energy F (g x)) μ := by
  refine (integrable_const ((L:ℝ)^2)).mono'
    ((energy_meas F).comp hg).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (energy_nonneg _ _)]
  exact energy_bound hF _

theorem segment_energy (hF : LipschitzWith L F) (hab : a ≤ b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), DifferentiableAt ℝ F (x+t • u)) :
    ‖F (x+b • u)-F (x+a • u)‖^2 ≤
      (b-a) * (‖u‖^2 * ∫ t in Ioc a b, energy F (x+t • u)) := by
  rcases hab.eq_or_lt with h|h
  · simp [h]
  let p := fun t : ℝ => x+t • u
  have hc : Continuous p := by unfold p;fun_prop
  have hl : LipschitzWith ‖u‖₊ p := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro t s
    rw [show p t-p s=(t-s) • u by unfold p;rw [sub_smul];abel,norm_smul,
      coe_nnnorm,mul_comm]
  let g := fun t => fderiv ℝ F (p t) u
  have hg : Measurable g :=
    (((ContinuousLinearMap.apply ℝ (Space n) u).continuous.measurable).comp
      ((measurable_fderiv ℝ F).comp hc.measurable))
  have hd' : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt (F ∘ p) (g t) t := by
    filter_upwards [hd] with t ht
    have hp : HasDerivAt p u t := by
      simpa [p] using ((hasDerivAt_id' t).smul_const u).const_add x
    exact ht.hasFDerivAt.comp_hasDerivAt t hp
  obtain ⟨hi,he⟩ := line_ftc (hF.comp hl) hab hg hd'
  have hu (t : ℝ) : ‖g t‖^2 ≤ ‖u‖^2 * energy F (p t) := by
    unfold energy
    rw [mul_comm,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
  have hv := (pull_int (μ:=volume.restrict (Ioc a b)) hc.measurable hF).const_mul (‖u‖^2)
  have hj : IntegrableOn (fun t => ‖g t‖^2) (Ioc a b) := by
    refine hv.mono' (hg.norm.pow_const _).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hu t
  have hm : (volume.restrict (Ioc a b)).real univ = b-a := by
    rw [Measure.real,Measure.restrict_apply_univ,← Measure.real,Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr hab)]
  have hb := jensen (hm.symm ▸ sub_pos.mpr h) hi.integrable hj.integrable
  rw [he,hm] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hab))
  rw [← integral_const_mul]
  exact integral_mono hj.integrable hv hu

end Planar.NJ

