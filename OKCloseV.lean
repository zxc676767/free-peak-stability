import OKShapeV


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {g : E → ℝ}

theorem dist_change (hs : 0<1+2*s) (hf : Law s f) (hg : Law s g) :
    FP.dist s g - tv g f ≤ FP.dist s f := by
  refine FP.lower hf (by decide) (adm hs) ?_
  intro w hw he
  have hi : Integrable (fun x => |g x-f x|) := (hg.integrable.sub hf.integrable).abs
  have hj : Integrable (fun x => |f x-w x|) := (hf.integrable.sub hw.integrable).abs
  have hh : (∫ x, |g x-w x|) ≤ ∫ x, |g x-f x|+|f x-w x| :=
    integral_mono (hg.integrable.sub hw.integrable).abs (hi.add hj) (fun x => abs_sub_le _ _ _)
  rw [integral_add hi hj] at hh
  have h := FP.upper (f:=g) hw he
  unfold tv at h ⊢
  linarith only [h,hh]

theorem tv_by_level (hf : Law s f) (hg : Law s g) (he : M f=M g)
    (h : ∀ y>0, HG.delta (level g y) (level f y) ≤
      2*k*volume.real (level g y)) : tv g f ≤ k := by
  have hp := hg.M_eq.1
  obtain ⟨hi,hm⟩ := NK.layer_mass_eq hp hg
  obtain ⟨hj,heq⟩ := HI.height_tv hp hg hf
  have hne : ∀ᵐ y : ℝ, y≠0 := by rw [ae_iff];simp
  have hw : (∫ y, HI.gap (M g) g f y) ≤
      ∫ y, (2*k)*(volume.real (HI.slice g (M g) y) * (M g*Real.exp (-y))) := by
    apply integral_mono_ae hj (hi.const_mul (2*k))
    filter_upwards [hne] with y hy
    rw [HI.gap_slice hp hg hf]
    have h₁ : HI.slice f (M g) y=HI.slice f (M f) y := by rw [he]
    rw [h₁,← mul_assoc (2*k)]
    apply mul_le_mul_of_nonneg_right _ (mul_pos hp (Real.exp_pos _)).le
    rcases lt_or_gt_of_ne hy with h'|h'
    · rw [JGTV.no_above hf h',JGTV.no_above hg h']
      simp [HG.delta]
    exact h y h'
  rw [heq,integral_const_mul,hm] at hw
  linarith only [hw]

theorem shift_delta (hu : 1≤u) (hg : 0≤γ) (ht : 0<t) (hv : v∈LB.slice u 0 1)
    (hd : v 0+v 1 ≤ d) (hd' : d≤1) :
    HG.delta (LB.slice u γ t) (tile u γ v t) ≤ 2*(2*d)*volume.real (LB.slice u γ t) := by
  let A := LB.slice u γ t
  let B := tile u γ v t
  have hA : IsCompact A := LB.compact ..
  have hB : IsCompact B := tile_compact ..
  have hd₀ := (add_nonneg hv.1.1 hv.2.1).trans hd
  have hx : t*(1-d)≤t := by linarith only [mul_nonneg ht.le hd₀]
  have hsub : LB.slice u γ (t*(1-d)) ⊆ A ∩ B := by
    intro x hx'
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hx'
    refine ⟨⟨⟨h₁,h₂.trans hx⟩,h₃,by linarith only [h₄,hx]⟩,mem_tile.mpr ?_⟩
    have hv₀ := mul_nonneg ht.le hv.1.1
    have hv₁ := mul_nonneg ht.le hv.2.1
    have he := mul_le_mul_of_nonneg_left hd ht.le
    exact ⟨add_nonneg h₁ hv₀,by linarith only [h₂,hv₁,he],add_nonneg h₃ hv₁,
      by linarith only [h₄,hv₀,he,mul_nonneg (sub_nonneg.mpr hu) hv₀]⟩
  have h₀ := measureReal_mono (μ:=volume) hsub (hA.inter hB).measure_lt_top.ne
  have h₁ := measureReal_diff_add_inter (μ:=volume) hB.measurableSet hA.measure_lt_top.ne
  have h₂ := measureReal_diff_add_inter (μ:=volume) hA.measurableSet hB.measure_lt_top.ne
  rw [inter_comm B A,show volume.real B=volume.real A from LP.move_vol ..] at h₂
  have h₃ : volume.real A - volume.real (LB.slice u γ (t*(1-d))) ≤ 2*d*volume.real A := by
    have hpos := zero_lt_one.trans_le hu
    have hv' := vol_pos hpos
    unfold A
    rw [slice_volume hpos hg ht.le,slice_volume hpos hg (mul_nonneg ht.le (sub_nonneg.mpr hd'))]
    linarith only [show 0≤V₀ u*t^2*d^2 by positivity,show 0≤γ*t*d by positivity]
  change HG.delta A B ≤ 2*(2*d)*volume.real A
  unfold HG.delta
  linarith only [h₀,h₁,h₂,h₃]

theorem Placed.close (hpl : Placed s u γ v f) (hs : 0<1+2*s) (hu : 1≤u) (hg : 0≤γ)
    (hd : v 0+v 1 ≤ d) (hd' : d≤1) :
    FP.dist s (lawFn s u γ) - 2*d ≤ FP.dist s f := by
  have hu' := zero_lt_one.trans_le hu
  obtain ⟨hf,hM,hl⟩ := normalized hs hu' hg
  refine le_trans (sub_le_sub_left ?_ _) (dist_change hs hpl.law hf)
  refine tv_by_level hpl.law hf ((hpl.peak hs hu' hg).trans hM.symm) ?_
  intro y hy
  rw [hl y hy,hpl.levels y hy]
  exact shift_delta hu hg (T_pos s hy) hpl.vertex hd hd'

end Planar.OK
