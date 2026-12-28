import XUResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XU
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {r s y z : ℝ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R₀ : ℕ → Trial m} {F : Dir (m+2) → ℝ}

open PC
private theorem segment_mass (hk : PR.Solid Y) (hr : Recovery Y 0 2 F E d R₀)
    {t : ℕ → ℝ} (ht : ∀ j, t j∈Ioo (0:ℝ) 1) :
    Tendsto (fun j => volume.real (ON.segment (R₀ j).A (R₀ j).B (t j))) atTop
      (𝓝 (volume.real Y)) := by
  have hu (j) := (R₀ j).G.H.left
  have hv (j) := (R₀ j).G.H.right
  have hi (j) := Ioo_subset_Icc_self (ht j)
  exact (hr.nearA.interval hr.nearB hk hu hv hi).mass hk
    (fun j => OQ.stable (hu j) (hv j) (hi j))

private theorem uniform_segment (hk : PR.Solid Y) (hr : Recovery Y 0 2 F E d R₀) :
    ∀ᶠ j in atTop, ∀ t∈Ioo (0:ℝ) 1,
      volume.real (ON.segment (R₀ j).A (R₀ j).B t) ≤ volume.real Y+1 := by
  let P := fun j t => volume.real (ON.segment (R₀ j).A (R₀ j).B t) ≤ volume.real Y+1
  have h (j) : ∃ v∈Ioo (0:ℝ) 1, P j v → ∀ t∈Ioo (0:ℝ) 1, P j t := by
    by_cases hj : ∀ t∈Ioo (0:ℝ) 1, P j t
    · exact ⟨1/2,by constructor <;> norm_num,fun _ => hj⟩
    push_neg at hj
    obtain ⟨w,hw,hh⟩ := hj
    exact ⟨w,hw,fun hp => (hh hp).elim⟩
  choose v hv hh using h
  filter_upwards [(segment_mass hk hr hv).eventually_lt_const (lt_add_one _)] with j hj
  exact hh j hj.le

private theorem raw_volume {f : Space (m+2) → ℝ} {P : Trial m} {τ : ℝ}
    (ht : 0<τ) (hy : 0<y)
    (hG : ∀ y≥0, level f y=T s y • OQ.mid P.A P.B + τ • ((2:ℝ) • P.B)) :
    volume.real (level f y) = (T s y+2*τ)^(m+2) *
      volume.real (ON.segment P.A P.B (phase s τ y)) := by
  have hu : 0<T s y+2*τ := add_pos (T_pos s hy) (by positivity)
  rw [←sections P ht hG hy,sectionAt,NI.smul_volume _ (inv_pos.mpr hu).le,
    inv_pow,←mul_assoc,mul_inv_cancel₀ (pow_pos hu _).ne',one_mul]

private theorem level_meas {f : Space (m+2) → ℝ} (hf : Law s f) :
    Measurable (fun y => Real.exp (-y)*volume.real (level f y)) := by
  have hm : Monotone (fun y => volume.real (level f y)) := by
    intro x y h
    exact measureReal_mono (NA.slice_mono f hf.M_eq.1 h)
      (hf.level_compact y).measure_lt_top.ne
  exact (measurable_id.neg.exp).mul hm.measurable

private theorem peak_identity {f : Space (m+2) → ℝ} (hf : Law s f)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    M f=1/(∫ y in Ioi (0:ℝ), Real.exp (-y)*volume.real (level f y)) := by
  have h := (FG.volume_rules (V₀:=1) (P:=fun y => volume.real (level f y))
    (by omega) hs hf (fun _ _ => (one_mul _).symm)).1
  simp only [BP.moment,mul_one,pow_one,pow_zero] at h
  exact (eq_div_iff (right_ne_zero_of_mul_eq_one h)).mpr h

/-- The recovery sequence's unnormalized layer mass converges to the
volume of the limiting body times the reference integral. -/
theorem mass_limit (hk : PR.Solid Y) (hr : Recovery Y 0 2 F E d R₀)
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R₀ j).A (R₀ j).B + l j • ((2:ℝ) • (R₀ j).B)) :
    Tendsto (fun j => ∫ y in Ioi (0:ℝ), Real.exp (-y)*volume.real (level (G j) y)) atTop
      (𝓝 (volume.real Y*FG.J (m+2) s 0)) := by
  rw [FG.J,BP.moment,←integral_const_mul]
  simp only [pow_zero,mul_one]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => JGTV.weight (m+2) s 2 y*(volume.real Y+1))
    (hG.mono fun _ hj => (level_meas hj.1).aestronglyMeasurable) ?_
    ((JGTV.weight_int hs (by norm_num : (0:ℝ)≤2)).integrable.mul_const _) ?_
  · filter_upwards [uniform_segment hk hr,hG,hl'.eventually_lt_const zero_lt_one] with j hb hj ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hp := T_pos s (show 0<y from hy)
    have ht' := hl j
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg),
      raw_volume (P:=R₀ j) ht' hy hj.2,JGTV.weight,BP.high,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (by linarith only [ht] : 2*l j≤2)) _) (Real.exp_pos _).le)
      (hb _ (phase_in s ht' hy)) measureReal_nonneg (by positivity)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hv := segment_mass hk hr (fun j => phase_in s (hl j) (show 0<y from hy))
  have hu := (hl'.const_mul 2).const_add (T s y)
  rw [mul_zero,add_zero] at hu
  have ht := ((hu.pow (m+2)).mul hv).const_mul (Real.exp (-y))
  rw [←mul_assoc,mul_comm _ (volume.real Y)] at ht
  refine ht.congr' ?_
  filter_upwards [hG] with j hj
  exact congrArg (Real.exp (-y)*·) (raw_volume (P:=R₀ j) (hl j) hy hj.2).symm

theorem peak_limit (hk : PR.Solid Y) (hr : Recovery Y 0 2 F E d R₀)
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R₀ j).A (R₀ j).B + l j • ((2:ℝ) • (R₀ j).B)) :
    Tendsto (fun j => M (G j)) atTop (𝓝 (1/(volume.real Y*FG.J (m+2) s 0))) := by
  have h := mass_limit hk hr hl hl' hs hG
  exact (tendsto_const_nhds.div h (mul_pos hk.pos (FG.J_pos hs)).ne').congr'
    (hG.mono fun _ hj => (peak_identity hj.1 hs).symm)

end Planar.XU
