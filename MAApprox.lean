import MAColumns

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


variable {D δ : ℝ} {u v : Fields n}

theorem Transport.actual_field (h : Transport A C X Y) (w : Space n) (hδ : 0 < δ)
    (he : volume.real C-1 ≤ D*δ^2) :
    ∃ u : Fields n, ‖u‖^2 ≤ 2*n*D ∧
      u =ᵐ[volume] C.indicator (fun x => cols (fderiv ℝ (scaled X w δ) x)) := by
  let f := fderiv ℝ (scaled X w δ)
  have hs : (fun x => hs2 (f x)) ≤ᵐ[volume.restrict C]
      fun x => (δ⁻¹)^2 * (n*(gap X x)^2) := by
    filter_upwards [ae_restrict_of_ae (s:=C) (h.lx.ae_differentiableAt (μ:=volume))]
      with x hx
    have hd := ((hx.hasFDerivAt.sub (hasFDerivAt_id (𝕜:=ℝ) x)).sub_const w).const_smul δ⁻¹
    have hi : f x = δ⁻¹ • strain X x := hd.fderiv
    rw [hi,hs2_smul]
    exact mul_le_mul_of_nonneg_left (hs2_op _) (sq_nonneg _)
  have hm : Measurable f := measurable_fderiv ℝ _
  have hi := (h.square.1.integrable.const_mul (n:ℝ)).const_mul ((δ⁻¹)^2)
  have hj : IntegrableOn (fun x => hs2 (f x)) C := by
    refine hi.mono' (hs2_cont.measurable.comp hm).aestronglyMeasurable ?_
    filter_upwards [hs] with x hx
    rwa [Real.norm_of_nonneg (hs2_nonneg _)]
  refine field_exists h.c.compact.measurableSet hm hj ((integral_mono_ae hj hi hs).trans ?_)
  rw [integral_const_mul,integral_const_mul]
  refine scaled_square hδ ?_ (by positivity) he
  exact (mul_le_mul_of_nonneg_left h.square.2 (Nat.cast_nonneg n)).trans_eq (by ring)

theorem Transport.adjusted_field (h : Transport A C X Y) (hδ : 0 < δ)
    (he : volume.real C-1 ≤ D*δ^2) :
    ∃ v : Fields n, ‖v‖^2 ≤ 2*D ∧
      v =ᵐ[volume] C.indicator (fun x => cols (adjusted X δ x)) :=
  field_exists h.c.compact.measurableSet (adjusted_meas _ _)
    (h.adjusted_energy hδ he).1 (h.adjusted_energy hδ he).2

theorem Transport.field_error (h : Transport A C X Y) (w : Space n) (hδ : 0 < δ)
    (he : volume.real C-1 ≤ D*δ^2)
    (hu : u =ᵐ[volume] C.indicator (fun x => cols (fderiv ℝ (scaled X w δ) x)))
    (hv : v =ᵐ[volume] C.indicator (fun x => cols (adjusted X δ x))) :
    Integrable (fun x => ‖(u-v) x‖) ∧
      (∫ x, ‖(u-v) x‖) ≤ (Real.sqrt n * (2*n*D))*δ := by
  let a := Real.sqrt n * (δ⁻¹*n)
  let b := fun x => a * (gap X x)^2
  have hi : Integrable (C.indicator b) :=
    IntegrableOn.integrable_indicator (h.square.1.integrable.const_mul a) h.c.compact.measurableSet
  have hh : (fun x => ‖(u-v) x‖) ≤ᵐ[volume] C.indicator b := by
    filter_upwards [Lp.coeFn_sub u v,hu,hv,h.adjusted_bound w hδ] with x hx hx' hx'' hb
    rw [hx,Pi.sub_apply,hx',hx'']
    by_cases ht : x∈C
    · rw [indicator_of_mem ht,indicator_of_mem ht,indicator_of_mem ht,cols_sub]
      exact (cols_le _).trans ((mul_le_mul_of_nonneg_left hb
        (Real.sqrt_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
    simp [ht]
  have hj : Integrable (fun x => ‖(u-v) x‖) := by
    refine hi.mono' (Lp.aestronglyMeasurable _).norm ?_
    filter_upwards [hh] with x hx
    rwa [Real.norm_of_nonneg (norm_nonneg _)]
  refine ⟨hj,(integral_mono_ae hj hi hh).trans ?_⟩
  rw [integral_indicator h.c.compact.measurableSet]
  unfold b a
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h.square.2.trans
    (mul_le_mul_of_nonneg_left he (by norm_num))) (by positivity)).trans_eq ?_
  field_simp
  ring

end Planar.LV

