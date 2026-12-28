import BAHCap

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAH
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v y B C t : ℝ} {f g : Space n → ℝ}
  {F G : ℕ → Space n → ℝ} {τ : ℕ → ℝ} {L : ℝ → ℝ} {j : ℕ}

variable {μ : Measure ℝ} {E : ℝ → ℝ} {U R : ℕ → ℝ → ℝ}

private theorem clip_int {A : ℝ → ℝ} (he : Integrable E μ) (he' : ∀ᵐ y ∂μ, 0<E y)
    (hu : AEStronglyMeasurable A μ) (hn : ∀ᵐ y ∂μ, 0≤A y) :
    Integrable (fun y => min (A y) (E y)) μ := by
  refine he.mono' (hu.inf he.1) ?_
  filter_upwards [hn,he'] with y h₁ h₂
  rw [Real.norm_of_nonneg (le_min h₁ h₂.le)]
  exact min_le_right _ _

private theorem clip_limit (he : Integrable E μ) (he' : ∀ᵐ y ∂μ, 0<E y)
    (hu : ∀ᶠ j in atTop, Integrable (U j) μ ∧ ∀ᵐ y ∂μ, 0≤U j y)
    (hl : ∀ᵐ y ∂μ, Tendsto (fun j => U j y) atTop (𝓝 (L y))) :
    Integrable (fun y => min (L y) (E y)) μ ∧
    Tendsto (fun j => ∫ y, min (U j y) (E y) ∂μ) atTop (𝓝 (∫ y, min (L y) (E y) ∂μ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hu
  have hk (j : ℕ) := hN (j+N) (by omega)
  have hm : AEStronglyMeasurable L μ :=
    aestronglyMeasurable_of_tendsto_ae (f:=fun j => U (j+N)) atTop
      (fun j => (hk j).1.1) (hl.mono fun _ hy => hy.comp (tendsto_add_atTop_nat N))
  have hp : ∀ᵐ y ∂μ, 0≤L y := by
    filter_upwards [hl,ae_all_iff.mpr (fun j => (hk j).2)] with y hy hr
    exact ge_of_tendsto (hy.comp (tendsto_add_atTop_nat N)) (Eventually.of_forall hr)
  refine ⟨clip_int he he' hm hp, ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun j y => min (U j y) (E y)) E (hu.mono fun j hj => hj.1.1.inf he.1) ?_ he ?_
  · filter_upwards [hu] with j hj
    filter_upwards [hj.2,he'] with y h₁ h₂
    rw [Real.norm_of_nonneg (le_min h₁ h₂.le)]
    exact min_le_right _ _
  filter_upwards [hl] with y hy
  exact hy.min tendsto_const_nhds

/-- An integrable envelope plus a moving positive error of vanishing mass.
No pointwise smallness of the error is required. -/
theorem moving_limit (he : Integrable E μ) (he' : ∀ᵐ y ∂μ, 0<E y)
    (hu : ∀ᶠ j in atTop, Integrable (U j) μ ∧ ∀ᵐ y ∂μ, 0≤U j y)
    (hl : ∀ᵐ y ∂μ, Tendsto (fun j => U j y) atTop (𝓝 (L y)))
    (hr : ∀ᶠ j in atTop, Integrable (R j) μ ∧ ∀ᵐ y ∂μ, 0≤R j y ∧ U j y≤E y+R j y)
    (hz : Tendsto (fun j => ∫ y, R j y ∂μ) atTop (𝓝 0)) :
    Integrable L μ ∧ Tendsto (fun j => ∫ y, U j y ∂μ) atTop (𝓝 (∫ y, L y ∂μ)) := by
  let A j y := U j y-min (U j y) (E y)
  let D y := L y-min (L y) (E y)
  have ha : ∀ᶠ j in atTop, Integrable (A j) μ ∧ ∀ᵐ y ∂μ, 0≤A j y := by
    filter_upwards [hu] with j hj
    exact ⟨hj.1.sub (clip_int he he' hj.1.1 hj.2), Eventually.of_forall fun y =>
      sub_nonneg.mpr (min_le_left _ _)⟩
  have hd : ∀ᵐ y ∂μ, Tendsto (fun j => A j y) atTop (𝓝 (D y)) :=
    hl.mono fun _ hy => hy.sub (hy.min tendsto_const_nhds)
  have hb : ∀ᶠ j in atTop, ∀ᵐ y ∂μ, A j y≤R j y := by
    filter_upwards [hr] with j hj
    filter_upwards [hj.2] with y hy
    exact sub_le_comm.mpr (le_min (sub_le_self _ hy.1) (sub_le_iff_le_add.mpr hy.2))
  have ht : Tendsto (fun j => ∫ y, A j y ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero' (ha.mono fun _ h => integral_nonneg_of_ae h.2) ?_ hz
    filter_upwards [ha,hr,hb] with j hj hk hb'
    exact integral_mono_ae hj.1 hk.1 hb'
  obtain ⟨hi,hd'⟩ := clip_limit he he' ha hd
  have hs : ∀ᵐ y ∂μ, 0≤min (D y) (E y) :=
    he'.mono fun _ h => le_min (sub_nonneg.mpr (min_le_left _ _)) h.le
  have h₀ : (∫ y, min (D y) (E y) ∂μ)=0 := by
    apply tendsto_nhds_unique hd'
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [ha] with j hj
      exact integral_nonneg_of_ae ((hj.2.and he').mono fun _ h => le_min h.1 h.2.le)
    filter_upwards [ha] with j hj
    exact integral_mono (clip_int he he' hj.1.1 hj.2) hj.1 (fun _ => min_le_left _ _)
  have heq : (fun y => min (L y) (E y)) =ᵐ[μ] L := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hs hi).mp h₀,he'] with y hy hp
    change min (D y) (E y)=0 at hy
    exact (sub_eq_zero.mp (le_antisymm
      ((min_le_iff.mp hy.le).resolve_right (not_le.mpr hp)) (sub_nonneg.mpr (min_le_left _ _)) :
      L y-min (L y) (E y) = 0)).symm
  obtain ⟨hi',hs'⟩ := clip_limit he he' hu hl
  have h := ht.add hs'
  rw [zero_add,integral_congr_ae heq] at h
  refine ⟨hi'.congr heq,h.congr' ?_⟩
  filter_upwards [ha,hu] with j hj hk
  rw [← integral_add hj.1 (clip_int he he' hk.1.1 hk.2)]
  simp only [A,sub_add_cancel]

end Planar.BAH