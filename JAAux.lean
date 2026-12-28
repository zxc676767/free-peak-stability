import JASample

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


def aux (b : ℝ) : ℝ → ℝ :=
  (Ici (0:ℝ)).indicator (fun x => Real.exp (-(x^b⁻¹)) / Real.Gamma (b+1))

theorem aux_meas (b : ℝ) : Measurable (aux b) :=
  Measurable.indicator (by fun_prop) measurableSet_Ici

theorem aux_pos (hb : 0 < b) {x : ℝ} : 0 < aux b x ↔ 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · rw [aux,indicator_of_mem (mem_Ici.mpr hx)]
    exact iff_of_true (by positivity) hx
  simp [aux,hx]

theorem aux_nn (hb : 0 < b) (x : ℝ) : 0 ≤ aux b x := by
  by_cases hx : 0 ≤ x
  · exact ((aux_pos hb).mpr hx).le
  simp [aux,hx]

theorem aux_log (hb : 0 < b) {x : ℝ} (hx : 0 ≤ x) :
    Real.log (aux b x) = -(x^b⁻¹) - Real.log (Real.Gamma (b+1)) := by
  rw [aux,indicator_of_mem (mem_Ici.mpr hx), Real.log_div (by positivity) (by positivity),Real.log_exp]

theorem aux_concave (hb : 0 < b) (hb' : b ≤ 1) :
    ConcaveOn ℝ {x | 0 < aux b x} (fun x => Real.log (aux b x)) := by
  rw [show {x | 0 < aux b x} = Ici 0 from Set.ext fun _ => aux_pos hb]
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy u v hu hv huv
  dsimp only
  rw [aux_log hb hx,aux_log hb hy,aux_log hb ((convex_Ici (0:ℝ)) hx hy hu hv huv)]
  have h := (convexOn_rpow (one_le_inv₀ hb |>.mpr hb')).2 hx hy hu hv huv
  simp only [smul_eq_mul] at h ⊢
  linarith only [h, congrArg (· * Real.log (Real.Gamma (b+1))) huv]

theorem lin_law (hb : 0 < b) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, f x ∂law b) = ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (density b x) * f x := by
  rw [law_eq hb]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (density_meas b).ennreal_ofReal (Eventually.of_forall fun x => ENNReal.ofReal_lt_top) _

theorem map_power (hb : 0 < b) :
    (law b).map (fun x => x^b) = volume.withDensity (fun x => ENNReal.ofReal (aux b x)) := by
  have hi := (Real.strictMonoOn_rpow_Ici_of_exponent_pos hb).injOn.mono Ioi_subset_Ici_self
  have hj : (fun x : ℝ => x^b) '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact Real.rpow_pos_of_pos hx _
    intro hy
    exact ⟨y^b⁻¹,Real.rpow_pos_of_pos hy _,Real.rpow_inv_rpow (le_of_lt hy) hb.ne'⟩
  have hd (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : HasDerivAt (fun t => t^b) (b*x^(b-1)) x :=
    Real.hasDerivAt_rpow_const (.inl (ne_of_gt hx))
  apply Measure.ext_of_lintegral
  intro g hg
  let w := fun x : ℝ => ENNReal.ofReal (aux b x) * g x
  have he : (∫⁻ x, w x) = ∫⁻ x in Ioi (0:ℝ), w x := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici,←lintegral_indicator measurableSet_Ici]
    congr 1
    ext x
    by_cases hx : 0 ≤ x <;> simp [w,aux,hx]
  rw [lintegral_map hg (by fun_prop),lin_law hb,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (aux_meas b).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans ?_ he.symm
  have he' := QL.jac measurableSet_Ioi hd hi w
  rw [hj] at he'
  rw [he']
  refine setLIntegral_congr_fun measurableSet_Ioi (Eventually.of_forall fun x hx => ?_)
  change 0 < x at hx
  dsimp only [w]
  rw [←mul_assoc,abs_of_pos (by positivity : 0 < b*x^(b-1)),←ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [density,aux,indicator_of_mem (mem_Ici.mpr (Real.rpow_nonneg hx.le _)),
    Real.rpow_rpow_inv hx.le hb.ne',Real.Gamma_add_one hb.ne']
  field_simp;ring

end Planar.JA
