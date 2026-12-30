import Z8FConcave
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8F
open ND Dimension CX Z7
set_option maxHeartbeats 900000
variable {n : ℕ} {f : Space n → ℝ} {a b c u v t x y z w r : ℝ} {g : ℝ → ℝ}


def law (f : Space n → ℝ) := Z7.lifted (sampling f) (information f)

def rho (f : Space n → ℝ) := (Ioi (0:ℝ)).indicator (CX.p (sampling f) (information f))

theorem prob (hf : Law 0 f) : IsProbabilityMeasure (law f) := by
  letI := hf.sampling_prob
  exact Z7.lp (info_meas hf)

theorem rho_ae (hf : Law 0 f) :
    rho f =ᵐ[volume] CX.p (sampling f) (information f) := by
  filter_upwards [measure_zero_iff_ae_nmem.mp (measure_singleton (0:ℝ))] with t ht
  rcases lt_or_gt_of_ne (show t ≠ 0 from ht) with h|h
  · simp [rho,not_lt.mpr h.le,p_zero (info_nn hf) h]
  simp [rho,h]

theorem rho_int (hf : Law 0 f) : Integrable (rho f) := by
  letI := hf.sampling_prob
  exact (p_int _ (info_meas hf)).congr (rho_ae hf).symm

theorem rho_nn (f : Space n → ℝ) (t : ℝ) : 0 ≤ rho f t :=
  indicator_nonneg (fun _ _ => p_nonneg _ _ _) _

theorem rho_bd (hf : Law 0 f) (t : ℝ) : rho f t ≤ 1 := by
  letI := hf.sampling_prob
  exact (indicator_le_self' (fun u _ => p_nonneg _ _ _) _).trans (p_bound (info_meas hf) t)

theorem rho_meas (hf : Law 0 f) : Measurable (rho f) := by
  letI := hf.sampling_prob
  exact (p_meas _ (info_meas hf)).indicator measurableSet_Ioi

theorem law_set (hf : Law 0 f) {D : Set ℝ} (hD : MeasurableSet D) :
    (law f).real D = ∫ u in D, rho f u := by
  letI := hf.sampling_prob
  rw [law,Z7.lifted,BP.Z_density _ (info_meas hf),Measure.real,withDensity_apply _ hD,
    ← ofReal_integral_eq_lintegral_ofReal (p_int _ (info_meas hf)).integrableOn
      (Eventually.of_forall (fun t => p_nonneg _ _ t)),
    ENNReal.toReal_ofReal (integral_nonneg fun t => p_nonneg _ _ t)]
  exact integral_congr_ae ((rho_ae hf).symm.filter_mono ae_restrict_le)

theorem rho_arc (hn : 0 < n) (hf : Law 0 f) :
    ∃ F : ℝ → ℝ, ConcaveOn ℝ (Ioi (0:ℝ)) F ∧ (∀ x : ℝ, 0 < x → 0 < F x) ∧
      ∀ x : ℝ, 0 < x → rho f x = Real.exp (-x)*(F x)^n := by
  obtain ⟨F,hF,he⟩ := info_arc hf hn
  refine ⟨F, ⟨convex_Ioi _,?_⟩, hF.pos,?_⟩
  · intro x hx y hy a b ha hb hab
    apply hF.chord _ _ _ _ _ hx hy _ ha hb hab (by simp [Ref.T])
    exact convex_Ioi (0:ℝ) hx hy ha hb hab
  intro x hx
  simp [rho,hx,CX.p,he _ hx]

theorem rho_pos (hn : 0 < n) (hf : Law 0 f) (ht : 0 < t) : 0 < rho f t := by
  obtain ⟨F,_,hF,he⟩ := rho_arc hn hf
  rw [he _ ht]
  exact mul_pos (Real.exp_pos _) (pow_pos (hF _ ht) _)

theorem rho_cont (hn : 0 < n) (hf : Law 0 f) (ht : 0 < t) :
    ContinuousAt (rho f) t := by
  obtain ⟨F,hF,_,he⟩ := rho_arc hn hf
  have hc : ContinuousOn F (Ioi (0:ℝ)) := by
    simpa only [isOpen_Ioi.interior_eq] using hF.continuousOn_interior
  have hd : ContinuousAt (fun x => Real.exp (-x)*(F x)^n) t :=
    ((Real.continuous_exp.continuousAt.comp continuousAt_id.neg).mul ((hc.continuousAt (Ioi_mem_nhds ht)).pow _))
  apply hd.congr
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact (he _ hx).symm

theorem rho_mix (hn : 0 < n) (hf : Law 0 f) : Mix (rho f) := by
  obtain ⟨F,hF,hp,he⟩ := rho_arc hn hf
  intro a b ha hb hab x y
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · have hz : 0 < a*x+b*y := by positivity
      have hr : F x^a*F y^b ≤ F (a*x+b*y) :=
        (Real.geom_mean_le_arith_mean2_weighted ha.le hb.le (hp x hx).le (hp y hy).le hab).trans
          (hF.2 hx hy ha.le hb.le hab)
      rw [he _ hx,he _ hy,he _ hz,Real.mul_rpow (Real.exp_pos _).le (pow_pos (hp _ hx) _).le,
        Real.mul_rpow (Real.exp_pos _).le (pow_pos (hp _ hy) _).le,Real.rpow_def_of_pos (Real.exp_pos _),Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.log_exp,
        mul_mul_mul_comm, ← Real.exp_add, show -x*a+ -y*b= -(a*x+b*y) by ring,
        ← Real.rpow_pow_comm (hp x hx).le,← Real.rpow_pow_comm (hp y hy).le]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [← mul_pow]
      exact pow_le_pow_left₀
        (mul_nonneg (Real.rpow_nonneg (hp x hx).le _) (Real.rpow_nonneg (hp y hy).le _)) hr _
    rw [show rho f y = 0 from indicator_of_not_mem (show y ∉ Ioi (0:ℝ) from hy) _,Real.zero_rpow hb.ne',mul_zero]
    exact rho_nn _ _
  rw [show rho f x = 0 from indicator_of_not_mem (show x ∉ Ioi (0:ℝ) from hx) _,Real.zero_rpow ha.ne',zero_mul]
  exact rho_nn _ _

end Planar.Z8F