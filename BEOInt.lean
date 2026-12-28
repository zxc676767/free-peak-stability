import BEOBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEO
open Dimension NP NJ OP OQ
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}

theorem residual_int (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : Integrable F (σ n)) (b : ℝ) (x : Space n) :
    Integrable (YJ.residual K F b x) (σ n) := by
  refine ((ICX.mul_continuous hf (ICX.radial_cont hk hi)).sub (QC.move_int hk hi b x)).congr ?_
  filter_upwards with ω
  simp only [Pi.sub_apply,YJ.residual,mul_sub]

theorem fee_int (hC : NullMeasurableSet C (σ n)) (hf : Integrable F (σ n)) (s c : ℝ) :
    Integrable (fun ω => fee n s c (ω∈C) (F ω)) (σ n) := by
  obtain ⟨D,hD,he⟩ := hC
  have h₁ : Integrable (fun ω => BBX.contact n s c (F ω)) (σ n) :=
    (hf.pos_part.mul_const _).add (hf.neg.pos_part.mul_const _)
  have h₂ : Integrable (fun ω => BBX.ordinary n s c (F ω)) (σ n) :=
    (hf.pos_part.mul_const _).add (hf.neg.pos_part.mul_const _)
  refine (Integrable.piecewise hD h₁.integrableOn h₂.integrableOn).congr ?_
  filter_upwards [he] with ω hω
  change (ω∈C)=(ω∈D) at hω
  simp only [piecewise,fee,hω]

theorem fit_nonneg (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (K : Set (Space n)) (F : Dir n → ℝ) (C : Set (Dir n)) (b : ℝ) (x : Space n) :
    0 ≤ fit s c K F C b x :=
  integral_nonneg fun _ =>
    (mul_nonneg (abs_nonneg _) (prices hn hs hc).1.le).trans (fee_lower hn hs hc _ _)

theorem value_le (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (K : Set (Space n)) (F : Dir n → ℝ) (C : Set (Dir n)) (b : ℝ) (x : Space n) :
    value s c K F C ≤ fit s c K F C b x := by
  refine le_trans (ciInf_le ?_ b) (ciInf_le ?_ x)
  · refine ⟨0,?_⟩
    rintro _ ⟨u,rfl⟩
    exact le_ciInf (fit_nonneg hn hs hc K F C u)
  refine ⟨0,?_⟩
  rintro _ ⟨y,rfl⟩
  exact fit_nonneg hn hs hc K F C b y

theorem fit_lower (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hk : PR.Solid K) (hi : 0∈interior K) (hf : Integrable F (σ n))
    (hC : NullMeasurableSet C (σ n)) (b : ℝ) (x : Space n) :
    QC.cost K F b x * low n s c ≤ fit s c K F C b x := by
  have h := residual_int hk hi hf b x
  have he : QC.cost K F b x = ∫ ω, |YJ.residual K F b x ω| ∂σ n := by
    apply integral_congr_ae
    filter_upwards with ω
    rw [YJ.residual,abs_mul,abs_of_pos (ICX.radial_pos hk hi _)]
  rw [he,← integral_mul_const]
  exact integral_mono (h.abs.mul_const _) (fee_int hC h s c) (fun _ => fee_lower hn hs hc _ _)

theorem fit_lip (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hk : PR.Solid K) (hi : 0∈interior K) (hf : Integrable F (σ n))
    (hg : Integrable G (σ n)) (hC : NullMeasurableSet C (σ n))
    (hR : ∀ ω, power K ω ≤ R) (b : ℝ) (x : Space n) :
    |fit s c K F C b x-fit s c K G C b x| ≤
      R*(∫ ω, |F ω-G ω| ∂σ n)*cap n s c := by
  have h₁ := fee_int hC (residual_int hk hi hf b x) s c
  have h₂ := fee_int hC (residual_int hk hi hg b x) s c
  rw [fit,fit,←integral_sub h₁ h₂,←integral_const_mul,←integral_mul_const,←Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((hf.sub hg).abs.const_mul R).mul_const _) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  apply (fee_lip hn hs hc _ _ _).trans
  have hp := prices hn hs hc
  apply mul_le_mul_of_nonneg_right _ (hp.1.le.trans hp.2)
  rw [YJ.residual,YJ.residual,←mul_sub,sub_sub_sub_cancel_right,abs_mul,
    abs_of_pos (ICX.radial_pos hk hi _)]
  exact mul_le_mul_of_nonneg_right (hR _) (abs_nonneg _)

end Planar.BEO
