import ICYBest
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICY
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p z x : Space n}
  {F R : Dir n → ℝ} {s c b ε : ℝ} {W : NJ.Edge n}

theorem minus_raw (hk : PR.Solid K) (hz : 0∈interior K) (F : Dir n → ℝ)
    (b : ℝ) (x : Space n) {C : Set (Dir n)} (hm : MeasurableSet C) :
    YJ.minus ((IBF.weight K).restrict C) (raw K F b x) =
    YJ.minus ((σ n).restrict C) (YJ.residual K F b x) := by
  rw [YJ.minus,YJ.minus,IBF.weight,restrict_withDensity hm,
    integral_withDensity_eq_integral_toReal_smul
      (ICX.radial_cont hk hz).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with ω
  have hp := (ICX.radial_pos hk hz ω).le
  rw [ENNReal.toReal_ofReal hp,smul_eq_mul,mul_max_of_nonneg _ _ hp,
    mul_zero,mul_neg,residual_eq]

theorem value_raw (hk : PR.Solid K) (hz : 0∈interior K)
    (F : Dir n → ℝ) (b : ℝ) (x p : Space n) (s : ℝ) :
    IDE.value n s (IBF.weight K) (supportMask K p) (raw K F b x) =
    IDE.value n s (σ n) (supportMask K p) (YJ.residual K F b x) := by
  have hm := (mask_compact hz hk p).measurableSet
  rw [IDE.value,IDE.value,minus_raw hk hz F b x hm,minus_raw hk hz F b x hm.compl,
    YJ.plus,YJ.plus,ICX.weight_integral hk hz]
  simp_rw [mul_max_of_nonneg _ _ (ICX.radial_pos hk hz _).le,mul_zero,residual_eq]

theorem aligned_best {A B C : ℕ → Set (Space n)} {δ : ℕ → ℝ}
    (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (h : OP.Aligned K A B C δ F) (hf : ICX.Factored K F) (hp : p∈K) (b : ℝ) (x : Space n) :
    let R := raw K F b x
    ∃ c∈Ioo (-1:ℝ) 1, Integrable (actual K p s c R) (IBF.weight K) ∧
      (∫ ω, actual K p s c R ω ∂IBF.weight K) =
        IDE.value n s (σ n) (supportMask K p) (YJ.residual K F b x) ∧
      Integrable (trial K p s c R) (σ n) ∧ Approximable K p (trial K p s c R) := by
  rw [← value_raw h.body h.center F b x p s]
  exact best_approx hn hs h.body h.center hp
    (raw_int (by omega) h.body h.center (h.square.integrable (by norm_num)) b x)
    (raw_factored hf b x)

end Planar.ICY
