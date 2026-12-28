import OKResult

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

attribute [local instance] LB.unit_prob
variable {F L : ℝ → ℝ} {A : ℝ → Set ℝ}

theorem ordinary_one (hs : 0<1+2*s) (hf : FG.QuantileData (ν s) (Z s) A F)
    (hc : c∈Ioo (-1:ℝ) 1) (he : cutoff (ν s) (Z s) = (1+c)/2) :
    (∫ t, |1-1*Z s t| ∂ν s) = F c + c*(1-1) := by
  letI := ν_prob hs
  let B := {x | Z s x < 1}
  obtain ⟨v,hv,ha⟩ := split_hi hf hc (Z_meas s) ((Z_pos hs).mono fun _ h => h.le)
    (Z_atomless hs 1) he.le
  have hm : MeasurableSet B := measurableSet_lt (Z_meas s) measurable_const
  have hc' := Ioo_subset_Icc_self hc
  have hi : Integrable (fun x => (A c).indicator (Z s) x - B.indicator (Z s) x) (ν s) :=
    (hf.int.indicator (hf.meas _ hc')).sub (hf.int.indicator hm)
  have hi' : ∀ᵐ x ∂ν s, 0 ≤ (A c).indicator (Z s) x - B.indicator (Z s) x := by
    filter_upwards [Z_pos hs,ha] with x hx h₁
    by_cases ha' : x∈A c
    · by_cases hb : x∈B <;> simp [ha',hb,hx.le]
    have hb : x∉B := not_lt.mpr (hv.trans (h₁.2 ha').le)
    simp [ha',hb]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hi' hi).mp (by
    rw [integral_sub (hf.int.indicator (hf.meas _ hc')) (hf.int.indicator hm),
      integral_indicator hm,integral_indicator (hf.meas _ hc'),hf.bias _ hc']
    exact sub_eq_zero.mpr he.symm)
  have h₁ : (∫ t, |1-1*Z s t| - c*(1-1*Z s t) ∂ν s) = F c := by
    rw [← mul_one (F c),← tilt_affine hf hc' 1 1]
    apply integral_congr_ae
    filter_upwards [hz,ha,Z_pos hs] with x h₀ h₂ h₃
    rw [one_mul]
    by_cases h : x∈A c
    · have hb : x∈B := by
        by_contra h'
        rw [indicator_of_mem h,indicator_of_not_mem h',sub_zero] at h₀
        exact h₃.ne' h₀
      rw [tilt_on h,abs_of_pos (sub_pos.mpr hb)]
      ring
    rw [tilt_off h,abs_of_neg (sub_neg.mpr (hv.trans_lt (h₂.2 h)))]
    ring
  have hi : Integrable (fun t => 1-1*Z s t) (ν s) :=
    (integrable_const _).sub (hf.int.const_mul _)
  rw [integral_sub hi.abs (hi.const_mul _),integral_const_mul,
    integral_sub (integrable_const _) (hf.int.const_mul _),integral_const_mul,Z_mass hs] at h₁
  simpa [Measure.real] using h₁

theorem cont_at (hs : 0<1+2*s) (hq : QData s F L) (hc : c∈Ioo (-1:ℝ) 1) :
    ContinuousAt (fun y => F (-y)) c ∧ ContinuousAt (other F L) c := by
  letI := ν_prob hs
  obtain ⟨⟨_,hf⟩,⟨_,hl⟩⟩ := hq
  have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.2,by linarith only [hc.1]⟩
  have h₁ : ContinuousOn F (Ioo (-1:ℝ) 1) := by
    simpa only [interior_Icc] using hf.strict.concaveOn.continuousOn_interior
  have h₂ : ContinuousOn L (Ioo (-1:ℝ) 1) := by
    simpa only [interior_Icc] using hl.strict.concaveOn.continuousOn_interior
  have hx : ContinuousAt (fun y => F (-y)) c :=
    (h₁.continuousAt (isOpen_Ioo.mem_nhds hc')).comp continuousAt_id.neg
  have hy : ContinuousAt (fun y => L (-y)) c :=
    (h₂.continuousAt (isOpen_Ioo.mem_nhds hc')).comp continuousAt_id.neg
  exact ⟨hx,(hx.mul hy).sqrt⟩

theorem threshold (hs : 0<1+2*s) (hh : Left s) (hq : QData s F L)
    (hp : LX.Peak F L c) (hg : F c < other F L c) :
    cutoff (ν s) (Z s) = (1+c)/2 := by
  letI := ν_prob hs
  have hc := at_peak hs hh hq hp
  refine le_antisymm hc.2.2.1 (le_of_not_gt ?_)
  intro h
  have hx : 2*cutoff (ν s) (Z s)-1<c := by linarith only [h]
  have hw : ∀ᶠ y : ℝ in 𝓝[<] c, c>y ∧ 2*cutoff (ν s) (Z s)-1<y ∧
      y∈Ioo (-1:ℝ) 1 ∧ F c < other F L y := by
    exact (show ∀ᶠ y : ℝ in 𝓝[<] c, c>y from self_mem_nhdsWithin).and
      (((eventually_gt_nhds hx).and ((show ∀ᶠ y in 𝓝 c, y∈Ioo (-1:ℝ) 1 from
        isOpen_Ioo.mem_nhds hc.1).and
        ((cont_at hs hq hc.1).2.eventually (eventually_gt_nhds hg)))).filter_mono
          nhdsWithin_le_nhds)
  obtain ⟨y,hy,h₁,hi,h₂⟩ := hw.exists
  obtain ⟨⟨_,hf⟩,_⟩ := hq
  obtain ⟨v,hv,hv'⟩ := split_hi hf hi (Z_meas s) ((Z_pos hs).mono fun _ h => h.le)
    (Z_atomless hs 1) (by linarith only [h₁])
  have hv₀ := zero_lt_one.trans_le hv
  have h₃ : F c < F y := (tangent hf hi hv₀ hv' (Ioo_subset_Icc_self hc.1) hy.ne').trans_le
    (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      ((div_le_one hv₀).mpr hv)) (sub_nonneg.mpr hy.le)))
  exact not_le.mpr (lt_min h₃ h₂) ((hp.2.2 (Ioo_subset_Icc_self hi)).trans_eq hc.2.1)

end Planar.OK
