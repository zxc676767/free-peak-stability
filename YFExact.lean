import YFConvergence

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YF
open Ref YH YJ
variable {n : ℕ} {s c P Q C : ℝ} {B : ℕ → ℝ → ℝ} {h k : ℕ → ℝ}

theorem fee_lipschitz (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (r u v : ℝ) :
    fee n s r u ≤ fee n s r v + |u-v| := by
  apply le_of_mul_le_mul_right _ (FG.J_pos hs)
  rw [add_mul,←fee_integral hs,←fee_integral hs,mul_comm |u-v|,←XT.mass n s,
    ←integral_mul_const,←integral_add (fee_height_int hn hs r v) ((XT.w_int hs).mul_const _)]
  apply integral_mono_ae (fee_height_int hn hs r u)
    ((fee_height_int hn hs r v).add ((XT.w_int hs).mul_const _))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Pi.add_apply,←mul_add,abs_sub_comm u]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (XT.w_pos n s hy).le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R H : Ω → ℝ}

theorem profile_upper (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hR : Integrable R μ) (hH : Integrable H μ) :
    YJ.loss n s μ R H ≤ YJ.gain n s c (plus μ R) (minus μ R) -
      c*(plus μ R*(a n s c-q n s)-minus μ R*(a n s (-c)-q n s)) +
      ∫ ω, |H ω-YJ.profile n s c (R ω)| ∂μ := by
  let G := fun ω => YJ.profile n s c (R ω)
  have hi : Integrable G μ := profile_int hR n s c
  have hf : ∀ ω, fee n s (R ω) (G ω)=YJ.bill n s c (R ω) (G ω) :=
    fun ω => (YJ.scalar hn hs hc _ _).2.mpr rfl
  have hh : Integrable (fun ω => |H ω-G ω|) μ := (hH.sub hi).abs
  rw [←profile_mass hR,←dual_value hR hi,←integral_add (dual_int hR hi n s c) hh]
  exact integral_mono (fee_int hn hs hR hH) ((dual_int hR hi n s c).add hh)
    (fun ω => (fee_lipschitz hn hs (R ω) (H ω) (G ω)).trans_eq
      (congrArg (· + |H ω-G ω|) (hf ω)))

/-- Exact stability criterion with moving residuals and intercepts but
only limiting balance, with no rate needed for either signed mass. -/
theorem convergence_iff {U V : ℕ → Ω → ℝ} (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hb : Balance n s c P Q)
    (hi : ∀ᶠ j in atTop, Integrable (U j) μ ∧ Integrable (V j) μ ∧ (∫ ω, V j ω ∂μ)=0)
    (hp : Tendsto (fun j => plus μ (U j)) atTop (𝓝 P))
    (hq : Tendsto (fun j => minus μ (U j)) atTop (𝓝 Q)) :
    Tendsto (fun j => YJ.loss n s μ (U j) (V j)) atTop (𝓝 (YJ.gain n s c P Q)) ↔
      Tendsto (fun j => ∫ ω, |V j ω-YJ.profile n s c (U j ω)| ∂μ) atTop (𝓝 0) := by
  refine ⟨convergence hn hs hc hi hp hq,?_⟩
  intro he
  have h₀ : Tendsto (fun j => YJ.gain n s c (plus μ (U j)) (minus μ (U j)))
      atTop (𝓝 (YJ.gain n s c P Q)) := (hp.mul_const _).add (hq.mul_const _)
  have h₁ := ((hp.mul_const (a n s c-q n s)).sub (hq.mul_const (a n s (-c)-q n s))).const_mul c
  unfold Balance at hb
  rw [hb,sub_self,mul_zero] at h₁
  have h₂ := (h₀.sub h₁).add he
  rw [sub_zero,add_zero] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ h₂
    (hi.mono fun _ hj => (dual hn hs hc hj.1 hj.2.1 hj.2.2).1)
    (hi.mono fun _ hj => profile_upper hn hs hc hj.1 hj.2.1)

end Planar.YF
