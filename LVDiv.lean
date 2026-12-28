import LVTrace

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


theorem tr_smul (a : ℝ) (L : Op n) : tr (a • L) = a*tr L := by
  simp only [tr,ContinuousLinearMap.smul_apply,real_inner_smul_right,Finset.mul_sum]

theorem Transport.div_bound (h : Transport A C X Y) (w : Space n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x, |tr (fderiv ℝ (scaled X w δ) x)| ≤
      (δ⁻¹ * (n+1:ℝ)) * deficit X Y x := by
  filter_upwards [h.lx.ae_differentiableAt (μ:=volume),h.ly.ae_differentiableAt (μ:=volume)]
    with x hx hy
  have hx' : ‖fderiv ℝ X x‖ ≤ 2 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=x) h.lx
  have hy' : ‖fderiv ℝ Y x‖ ≤ 2 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=x) h.ly
  have hd := ((hx.hasFDerivAt.sub (hasFDerivAt_id (𝕜:=ℝ) x)).sub_const w).const_smul δ⁻¹
  have he : fderiv ℝ (scaled X w δ) x =
      δ⁻¹ • (fderiv ℝ X x - ContinuousLinearMap.id ℝ (Space n)) := hd.fderiv
  rw [he,tr_smul,abs_mul,abs_of_pos (inv_pos.mpr hδ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (trace_bound hx' hy' (derivative_sum h.sum hx hy)
    (h.symm x hx)) (inv_pos.mpr hδ).le

theorem Transport.divergence (h : Transport A C X Y) (w : Space n) {δ D : ℝ}
    (hδ : 0 < δ) (he : volume.real C - 1 ≤ D*δ^2) :
    IntegrableOn (fun x => |tr (fderiv ℝ (scaled X w δ) x)|) C ∧
      (∫ x in C, |tr (fderiv ℝ (scaled X w δ) x)|) ≤ (n+1:ℝ)*D*δ := by
  have hm : Continuous (tr (n:=n)) := by unfold tr; fun_prop
  have hb := ae_restrict_of_ae (s:=C) (h.div_bound w hδ)
  have hi := h.loss_int.integrable.const_mul (δ⁻¹ * (n+1:ℝ))
  have hj : IntegrableOn (fun x => |tr (fderiv ℝ (scaled X w δ) x)|) C := by
    refine hi.mono' (hm.abs.measurable.comp (measurable_fderiv ℝ (scaled X w δ))).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    rwa [Real.norm_eq_abs,abs_abs]
  refine ⟨hj,(integral_mono_ae hj hi hb).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h.loss_bound.trans he) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem Transport.symmetric (h : Transport A C X Y) (w : Space n) (δ : ℝ) :
    ∀ᵐ x, ∀ u v, ⟪fderiv ℝ (scaled X w δ) x u,v⟫ =
      ⟪u, fderiv ℝ (scaled X w δ) x v⟫ := by
  filter_upwards [h.lx.ae_differentiableAt (μ:=volume)] with x hx
  intro u v
  have hd := ((hx.hasFDerivAt.sub (hasFDerivAt_id (𝕜:=ℝ) x)).sub_const w).const_smul δ⁻¹
  have he : fderiv ℝ (scaled X w δ) x =
      δ⁻¹ • (fderiv ℝ X x - ContinuousLinearMap.id ℝ (Space n)) := hd.fderiv
  simp only [he,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply,real_inner_smul_left,real_inner_smul_right,
    inner_sub_left,inner_sub_right,h.symm x hx]

theorem divergence_tends {A C : ℕ → Set (Space n)}
    {X Y : ℕ → Space n → Space n} (w : ℕ → Space n) {δ : ℕ → ℝ} {D : ℝ}
    (h : ∀ j, Transport (A j) (C j) (X j) (Y j))
    (hδ : ∀ j, 0 < δ j) (ht : Tendsto δ atTop (𝓝 0))
    (he : ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2) :
    Tendsto (fun j => ∫ x in C j, |tr (fderiv ℝ (scaled (X j) (w j) (δ j)) x)|)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _))
    (fun j => ((h j).divergence (w j) (hδ j) (he j)).2) ?_
  simpa only [mul_zero] using ht.const_mul ((n+1:ℝ)*D)

end Planar.LV


