import YFSupport

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YF
open Ref YH YJ
variable {n : ℕ} {s c P Q C : ℝ} {B : ℕ → ℝ → ℝ} {h k : ℕ → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R H : Ω → ℝ} {δ : ℝ}

def variation (n : ℕ) (s c δ P Q : ℝ) :=
  P*(a n s (c-δ)-a n s (c+δ))+Q*(a n s (-(c+δ))-a n s (-(c-δ)))

theorem profile_mass (hR : Integrable R μ) (n : ℕ) (s c : ℝ) :
    (∫ ω, YJ.profile n s c (R ω) ∂μ) =
      plus μ R*(a n s c-q n s)-minus μ R*(a n s (-c)-q n s) := by
  have hm : Integrable (fun ω => max (-R ω) 0) μ := hR.neg.pos_part
  unfold YJ.profile plus minus
  rw [integral_sub (hR.pos_part.mul_const _) (hm.mul_const _),
    integral_mul_const,integral_mul_const]

theorem variation_mass (hR : Integrable R μ) (n : ℕ) (s c δ : ℝ) :
    (∫ ω, YJ.profile n s (c-δ) (R ω)-YJ.profile n s (c+δ) (R ω) ∂μ) =
      variation n s c δ (plus μ R) (minus μ R) := by
  rw [integral_sub (profile_int hR n s (c-δ)) (profile_int hR n s (c+δ)),
    profile_mass hR,profile_mass hR,variation]
  ring

/-- The global primal distance to the prescribed profile is controlled by
the dual gap divided by any admissible increment, plus the oscillation
of the reciprocal quantiles weighted by the two signed masses. -/
theorem stability (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hδ : 0<δ) (hl : c-δ∈Ioo (-1:ℝ) 1) (hr : c+δ∈Ioo (-1:ℝ) 1)
    (hR : Integrable R μ) (hH : Integrable H μ) (hm : (∫ ω, H ω ∂μ)=0) :
    δ*(∫ ω, |H ω-YJ.profile n s c (R ω)| ∂μ) ≤
      YJ.loss n s μ R H-YJ.gain n s c (plus μ R) (minus μ R) +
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
  rw [integral_add h₁ (h₂.const_mul δ),integral_sub hi hj,dual_value hR hH,hm,mul_zero,
    sub_zero,integral_const_mul,integral_const_mul,variation_mass hR] at hh
  exact hh

theorem variation_zero (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (P Q : ℝ) :
    Tendsto (fun δ => variation n s c δ P Q) (𝓝 0) (𝓝 0) := by
  have h₀ : ContinuousAt (fun δ => variation n s c δ P Q) 0 := by
    have hl : ContinuousAt (fun δ : ℝ => a n s (c-δ)) 0 :=
      (a_contAt hs (show c-(0:ℝ)∈Ioo (-1:ℝ) 1 by simpa using hc)).comp
        (continuousAt_const.sub continuousAt_id)
    have hr : ContinuousAt (fun δ : ℝ => a n s (c+δ)) 0 :=
      (a_contAt hs (show c+(0:ℝ)∈Ioo (-1:ℝ) 1 by simpa using hc)).comp
        (continuousAt_const.add continuousAt_id)
    have hl' : ContinuousAt (fun δ : ℝ => a n s (-(c-δ))) 0 :=
      (a_contAt hs (YJ.flip (show c-(0:ℝ)∈Ioo (-1:ℝ) 1 by simpa using hc))).comp (f:=fun δ => -(c-δ))
        (continuousAt_const.sub continuousAt_id).neg
    have hr' : ContinuousAt (fun δ : ℝ => a n s (-(c+δ))) 0 :=
      (a_contAt hs (YJ.flip (show c+(0:ℝ)∈Ioo (-1:ℝ) 1 by simpa using hc))).comp (f:=fun δ => -(c+δ))
        (continuousAt_const.add continuousAt_id).neg
    exact (continuousAt_const.mul (hl.sub hr)).add (continuousAt_const.mul (hr'.sub hl'))
  simpa [variation] using h₀.tendsto

end Planar.YF
