import YFExact
import YBIntegral

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YB
open Ref YH
variable {n : ℕ} {s : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R H : Ω → ℝ}

/-- The signed height integral detects precisely the mean intercept.
No finiteness assumption on the angular measure is needed. -/
theorem mass_signed_general (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hR : Integrable R μ) (hH : Integrable H μ) :
    (∫ y in Ioi (0:ℝ), Real.exp (-y)*(T s y^n*(∫ ω, traceFn n s R H y ω ∂μ))) =
      -(∫ ω, H ω ∂μ)*FG.J n s 0 := by
  let U := ∫ ω, R ω ∂μ
  let V := ∫ ω, H ω ∂μ
  have he (y : ℝ) : Real.exp (-y)*(T s y^n*(∫ ω, traceFn n s R H y ω ∂μ)) =
      XT.w n s y*(T s y)⁻¹*U-XT.w n s y*(q n s*U+V) := by
    unfold traceFn XT.w U V
    rw [integral_sub (hR.const_mul _) hH,integral_const_mul]
    ring
  simp_rw [he]
  rw [integral_sub ((mean_int hn hs).mul_const U) ((XT.w_int hs).mul_const (q n s*U+V)),
    integral_mul_const,integral_mul_const,mean_integral hn hs,XT.mass]
  unfold V
  ring

end Planar.YB

namespace Planar.YF
open Ref YH YJ
variable {n : ℕ} {s c δ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {R H : Ω → ℝ}

alias mass_signed_general := YB.mass_signed_general

/-- Quantitative stability retaining the signed mass error. -/
theorem stability_general (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hδ : 0<δ) (hl : c-δ∈Ioo (-1:ℝ) 1) (hr : c+δ∈Ioo (-1:ℝ) 1)
    (hR : Integrable R μ) (hH : Integrable H μ) :
    δ*(∫ ω, |H ω-YJ.profile n s c (R ω)| ∂μ) ≤
      YJ.loss n s μ R H-(YJ.gain n s c (plus μ R) (minus μ R)-c*(∫ ω, H ω ∂μ)) +
      δ*variation n s c δ (plus μ R) (minus μ R) := by
  have hi := fee_int hn hs hR hH
  have hj := dual_int hR hH n s c
  have ha := profile_int hR n s (c-δ)
  have hb := profile_int hR n s (c+δ)
  have h₁ : Integrable (fun ω => fee n s (R ω) (H ω)-bill n s c (R ω) (H ω)) μ := hi.sub hj
  have h₂ : Integrable (fun ω => YJ.profile n s (c-δ) (R ω)-YJ.profile n s (c+δ) (R ω)) μ :=
    ha.sub hb
  have h₃ : Integrable (fun ω => |H ω-YJ.profile n s c (R ω)|) μ :=
    (hH.sub (profile_int hR n s c)).abs
  have hh := integral_mono (h₃.const_mul δ) (h₁.add (h₂.const_mul δ))
    (fun ω => scalar_stability hn hs hc hδ hl hr (R ω) (H ω))
  simp only [Pi.add_apply] at hh
  rw [integral_add h₁ (h₂.const_mul δ),integral_sub hi hj,dual_value hR hH,
    integral_const_mul,integral_const_mul,variation_mass hR] at hh
  exact hh


theorem dual_general (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hR : Integrable R μ) (hH : Integrable H μ) :
    YJ.gain n s c (plus μ R) (minus μ R)-c*(∫ ω, H ω ∂μ) ≤ YJ.loss n s μ R H := by
  rw [←dual_value hR hH]
  exact integral_mono (dual_int hR hH n s c) (fee_int hn hs hR hH)
    (fun ω => (YJ.scalar hn hs hc (R ω) (H ω)).1)

/-- Intercept profiles can have a small nonzero mass at each index.
Vanishing mass error suffices for the sharp L¹ equality criterion. -/
theorem convergence_fixed {H : ℕ → Ω → ℝ} (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hR : Integrable R μ)
    (hb : Balance n s c (plus μ R) (minus μ R))
    (hi : ∀ᶠ j in atTop, Integrable (H j) μ)
    (hm : Tendsto (fun j => ∫ ω, H j ω ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => YJ.loss n s μ R (H j)) atTop (𝓝 (score n s (plus μ R) (minus μ R))) ↔
      Tendsto (fun j => ∫ ω, |H j ω-YJ.profile n s c (R ω)| ∂μ) atTop (𝓝 0) := by
  rw [score_eq hn hs (plus_nn _ _) (minus_nn _ _) hc hb]
  let L := YJ.gain n s c (plus μ R) (minus μ R)
  have h₀ := (hm.const_mul c).const_sub L
  rw [mul_zero,sub_zero] at h₀
  constructor
  · intro he
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have ht : Tendsto (fun δ => variation n s c δ (plus μ R) (minus μ R)) (𝓝[>] 0) (𝓝 0) :=
      (variation_zero hs hc _ _).mono_left nhdsWithin_le_nhds
    have hsmall : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ<min (c+1) (1-c) :=
      mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds
        (lt_min (by linarith only [hc.1]) (by linarith only [hc.2])))
    have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0<δ := self_mem_nhdsWithin
    obtain ⟨δ,hδ,hδ',hv⟩ := (hpos.and (hsmall.and (ht.eventually_lt_const hε))).exists
    have hl : c-δ∈Ioo (-1:ℝ) 1 := ⟨by linarith only [(lt_min_iff.mp hδ').1],
      by linarith only [hc.2,hδ]⟩
    have hr : c+δ∈Ioo (-1:ℝ) 1 :=
      ⟨by linarith only [hc.1,hδ],by linarith only [(lt_min_iff.mp hδ').2]⟩
    have h₁ := (he.sub h₀).add_const (δ*variation n s c δ (plus μ R) (minus μ R))
    rw [show YJ.gain n s c (plus μ R) (minus μ R)-L=0 from sub_self _,zero_add] at h₁
    filter_upwards [hi,h₁.eventually_lt_const (mul_lt_mul_of_pos_left hv hδ)] with j hj hj'
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
    exact lt_of_mul_lt_mul_left
      ((stability_general hn hs hc hδ hl hr hR hj).trans_lt hj') hδ.le
  intro he
  have h₁ := he.const_add L
  rw [add_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ h₁
    (hi.mono fun _ hj => dual_general hn hs hc hR hj) ?_
  filter_upwards [hi] with j hj
  have hu := profile_upper hn hs hc hR hj
  unfold Balance at hb
  rw [hb,sub_self,mul_zero,sub_zero] at hu
  exact hu

end Planar.YF
