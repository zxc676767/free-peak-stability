import LBControl

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

variable {p : ℝ} {K : Set E}

theorem scaled_iff (u γ t : ℝ) (hp : 0<p) (q : E) :
    p • q ∈ slice u (p*γ) (p*t) ↔ q ∈ slice u γ t := by
  simp only [slice,mem_setOf_eq,mem_Icc,PiLp.smul_apply,smul_eq_mul]
  rw [show p*t+p*γ+(u-1)*(p*q 0)=p*(t+γ+(u-1)*q 0) by ring,
    mul_le_mul_left hp,mul_le_mul_left hp,mul_nonneg_iff_of_pos_left hp,
    mul_nonneg_iff_of_pos_left hp]

theorem shift_back (s τ t : ℝ) :
    T s t - Real.exp (-s*τ)*T (-s) τ = Real.exp (-s*τ)*T s (t-τ) := by
  have he := shift_add s τ (t-τ)
  rw [show τ+(t-τ)=t by ring] at he
  linarith only [he]

theorem input_iff (hs : 0<1+2*s) (hu : 0<u) (hγ : 0<γ)
    (hτ : τ = shift (lawFn s u γ) g) (hg : Law s g) (hp : p=Real.exp (-s*τ))
    (t : ℝ) (x : E) :
    p • x ∈ model u (p*γ) (T (-s) τ/γ) (T s t) ↔
      M g*Real.exp (-t) ≤ lawFn s u γ x := by
  obtain ⟨hf,hm,_⟩ := normalized hs hu hγ.le
  have hp' : 0<p := hp.symm ▸ Real.exp_pos _
  have he : T s t-p*γ*(T (-s) τ/γ)=p*T s (t-τ) := by
    rw [mul_assoc,mul_div_cancel₀ _ hγ.ne',hp,shift_back]
  have hm' := hf.M_eq.1
  have hx : M g*Real.exp (-t)=M (lawFn s u γ)*Real.exp (-(t-τ)) := by
    rw [show -(t-τ)=τ+(-t) by ring,Real.exp_add,← mul_assoc,hτ,shift,Real.exp_sub,
      Real.exp_log hg.M_eq.1,Real.exp_log hm',mul_div_cancel₀ _ hm'.ne']

  rw [model,mem_setOf_eq,he,mul_nonneg_iff_of_pos_left hp',scaled_iff _ _ _ hp',hx]
  have ht : 0 ≤ T s (t-τ) ↔ 0≤t-τ := by
    simpa only [T_zero] using (T_strict s).le_iff_le (a:=0) (b:=t-τ)
  rw [ht]
  by_cases h : 0≤t-τ
  · rw [and_iff_right h,hm]
    exact (lev (one_div_pos.mpr (mass_pos hs hu hγ.le)) h).symm
  have hlt := Real.one_lt_exp_iff.mpr (neg_pos.mpr (not_le.mp h))
  have hw := (hf.M_eq.2 x).trans_lt (lt_mul_of_one_lt_right hm' hlt)
  exact iff_of_false (fun h' => h h'.1) (not_le.mpr hw)

theorem gauge_iff (hg : Law s g) (hK : Solid K) (h₀ : 0∈K) (hp : 0<p)
    (hG : g=TD.gauge s (M g) K z) (ht : 0<t) (x : E) :
    M g*Real.exp (-t) ≤ g (z+(T s t/p) • x) ↔ x∈shell K 0 p := by
  have hw := (congrArg (fun G => M g * Real.exp (-t) ≤ G (z+(T s t/p) • x)) hG).to_iff.trans
    (TD.level_gauge hg.M_eq.1 hK h₀ ht)
  have ht' := T_pos s ht
  rw [hw,shell_iff hp,shell_iff ht',sub_zero,add_sub_cancel_left,smul_smul,
    show (T s t)⁻¹*(T s t/p)=p⁻¹ by field_simp]

theorem shell_solid (hK : Solid K) (hp : 0<p) : Solid (shell K 0 p) := by
  simpa only [dilate,hom,shell,smul_zero,add_zero,zero_add] using hK.dilation 0 hp

end Planar.LB
