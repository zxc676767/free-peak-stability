import NJSegment
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

theorem translate_ae (hF : LipschitzWith L F) (u : Space n) :
    ∀ᵐ x, ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), DifferentiableAt ℝ F (x+t • u) := by
  have hm : Measurable (fun p : Space n × ℝ => p.1+p.2 • u) := by fun_prop
  apply (Measure.ae_ae_comm (p:=fun (x : Space n) (t : ℝ) => DifferentiableAt ℝ F (x+t • u))
    ((measurableSet_of_differentiableAt ℝ F).preimage hm)).mpr
  exact Eventually.of_forall fun t => (measurePreserving_add_right volume (t • u)).quasiMeasurePreserving.ae (hF.ae_differentiableAt (μ:=volume))

theorem shift_le {g : Space n → ℝ} (hs : IsCompact S)
    (hc : IsCompact C) (hi : IntegrableOn g C) (hn : ∀ x, 0≤g x)
    (hu : ∀ x∈S, x+u∈C) :
    (∫ x in S, g (x+u)) ≤ ∫ x in C, g x := by
  let f := C.indicator g
  have hj : Integrable (fun x => f (x+u)) :=
    ((measurePreserving_add_right volume u).integrable_comp
      (hi.integrable_indicator hc.measurableSet).1).mpr (hi.integrable_indicator hc.measurableSet)
  have h := setIntegral_le_integral (s:=S) hj
    (Eventually.of_forall fun x => Set.indicator_nonneg (fun y _ => hn y) _)
  rw [integral_add_right_eq_self (μ:=volume) f u] at h
  unfold f at h
  rw [integral_indicator hc.measurableSet] at h
  refine le_trans (le_of_eq ?_) h
  exact setIntegral_congr_fun hs.measurableSet (fun x hx => (indicator_of_mem (hu x hx) g).symm)

theorem shift_segment (hF : LipschitzWith L F) (hs : IsCompact S)
    (hc : IsCompact C) (hn : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x∈S, x+t • u∈C) (hu : ‖u‖ ≤ r) :
    (∫ x in S, ‖F (x+u)-F x‖^2) ≤ r^2 * ∫ x in C, energy F x := by
  let μ := volume.restrict S
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
  letI : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  let g := fun (x : Space n) (t : ℝ) => energy F (x+t • u)
  have hi : Integrable (Function.uncurry g) (μ.prod ν) :=
    pull_int (g:=fun p : Space n × ℝ => p.1+p.2 • u) (by fun_prop) hF
  have hj (t : ℝ) (ht : t∈Ioc (0:ℝ) 1) :
      (∫ x in S, g x t) ≤ ∫ x in C, energy F x := by
    refine shift_le (u:=t • u) hs hc (LV.sqgrad_int hF) (energy_nonneg F) ?_
    exact hn t ht
  have hk : (∫ x, ∫ t, g x t ∂ν ∂μ) ≤ ∫ x in C, energy F x := by
    rw [integral_integral_swap hi]
    refine le_trans (integral_mono_ae hi.integral_prod_right
      (integrable_const (∫ x in C, energy F x)) ?_) ?_
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
      exact hj t ht
    simp [ν,Real.volume_real_Ioc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (sq_nonneg r))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _))
    (hi.integral_prod_left.const_mul _) ?_
  filter_upwards [ae_restrict_of_ae (s:=S) (translate_ae hF u)] with x hx
  have hv := segment_energy hF zero_le_one hx
  simp only [one_smul,zero_smul,add_zero,sub_zero,one_mul] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu _)
    (integral_nonneg fun _ => energy_nonneg _ _))

theorem shift_energy (hF : LipschitzWith L F) (hs : IsCompact S)
    (hc : IsCompact C) (hn : cthickening r S ⊆ C) (hu : ‖u‖ ≤ r) :
    (∫ x in S, ‖F (x+u)-F x‖^2) ≤ r^2 * ∫ x in C, energy F x := by
  refine shift_segment hF hs hc ?_ hu
  intro t ht x hx
  apply hn
  refine mem_cthickening_of_dist_le _ _ _ _ hx ?_
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans hu

end Planar.NJ


