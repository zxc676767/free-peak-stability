import YFStability

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YF
open Ref YH YJ
variable {n : ℕ} {s c P Q C : ℝ} {B : ℕ → ℝ → ℝ} {h k : ℕ → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {R H : ℕ → Ω → ℝ} {δ : ℝ}

/-- This statement allows both signed masses and the entire angular
residual to vary. No compactness of the intercept profiles is assumed. -/
theorem convergence (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hi : ∀ᶠ j in atTop, Integrable (R j) μ ∧ Integrable (H j) μ ∧ (∫ ω, H j ω ∂μ)=0)
    (hp : Tendsto (fun j => plus μ (R j)) atTop (𝓝 P))
    (hq : Tendsto (fun j => minus μ (R j)) atTop (𝓝 Q))
    (he : Tendsto (fun j => YJ.loss n s μ (R j) (H j)) atTop (𝓝 (YJ.gain n s c P Q))) :
    Tendsto (fun j => ∫ ω, |H j ω-YJ.profile n s c (R j ω)| ∂μ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto (fun δ => variation n s c δ P Q) (𝓝[>] 0) (𝓝 0) :=
    (variation_zero hs hc P Q).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ<min (c+1) (1-c) :=
    mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds
      (lt_min (by linarith only [hc.1]) (by linarith only [hc.2])))
  have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0<δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ₀,hδ',hv⟩ := (hpos.and (hsmall.and (ht.eventually_lt_const hε))).exists
  have hl : c-δ∈Ioo (-1:ℝ) 1 := ⟨by linarith only [(lt_min_iff.mp hδ').1],
    by linarith only [hc.2,hδ₀]⟩
  have hr : c+δ∈Ioo (-1:ℝ) 1 :=
    ⟨by linarith only [hc.1,hδ₀],by linarith only [(lt_min_iff.mp hδ').2]⟩
  have h₀ : Tendsto (fun j => YJ.gain n s c (plus μ (R j)) (minus μ (R j)))
      atTop (𝓝 (YJ.gain n s c P Q)) := (hp.mul_const _).add (hq.mul_const _)
  have h₁ : Tendsto (fun j => variation n s c δ (plus μ (R j)) (minus μ (R j)))
      atTop (𝓝 (variation n s c δ P Q)) := (hp.mul_const _).add (hq.mul_const _)
  have h₂ := (he.sub h₀).add (h₁.const_mul δ)
  rw [sub_self,zero_add] at h₂
  filter_upwards [hi,h₂.eventually_lt_const (mul_lt_mul_of_pos_left hv hδ₀)] with j hj hj'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  exact lt_of_mul_lt_mul_left
    ((stability hn hs hc hδ₀ hl hr hj.1 hj.2.1 hj.2.2).trans_lt hj') hδ₀.le

end Planar.YF
