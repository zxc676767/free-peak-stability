import IACContact
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}
open KY
variable {A : ℝ} {D : Dual n → ℝ}

/-- Compare two obstacle errors without assuming the marked point is inside
the approximating bodies. E is a prescribed nonnegative approximation error. -/
def remainder (C : Set (Space n)) (x : Space n) (δ : ℝ) (D : Dual n → ℝ)
    (F E : Dir n → ℝ) (ω : Dir n) :=
  max (violation C x δ (field C D) ω - violation C x δ F ω - E ω) 0

theorem remainder_nonneg (E : Dir n → ℝ) :
    0≤remainder C x δ D F E ω := le_max_right _ _

theorem remainder_bound {E : Dir n → ℝ} (h : 0≤E ω) :
    remainder C x δ D F E ω ≤ max (F ω-field C D ω-E ω) 0 := by
  unfold remainder violation
  refine max_le ?_ (le_max_right _ _)
  let b := (nu C 0 ω x-1)/δ
  rcases le_total (b-field C D ω) 0 with h₁|h₁
  · rw [max_eq_right h₁]
    exact (sub_nonpos.mpr ((sub_nonpos.mpr (le_max_right _ _)).trans h)).trans (le_max_right _ _)
  rw [max_eq_left h₁]
  refine le_trans ?_ (le_max_left _ _)
  change b-_ - max (b-F ω) 0 - _ ≤ _
  linarith only [le_max_left (b-F ω) 0]

theorem remainder_point {E : Dir n → ℝ} (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hZ : Tendsto Z atTop (𝓝 x)) (hc : Continuous D)
    (hw : Tendsto (fun j => nu (S j) 0 ω) atTop (𝓝 (nu K 0 ω)))
    (hx : nu K 0 ω x≤1) (he : 0≤E ω)
    (hsign : nu K 0 ω x=1 → F ω ≤ field K D ω+E ω) :
    Tendsto (fun j => remainder (S j) (Z j) (d j) D F E ω) atTop (𝓝 0) := by
  have hf : Tendsto (fun j => field (S j) D ω) atTop (𝓝 (field K D ω)) :=
    (hc.tendsto _).comp hw
  rcases hx.eq_or_lt with h|h
  · have hl := (((hf.const_sub (F ω)).sub_const (E ω))).max (tendsto_const_nhds (x:=(0:ℝ)))
    rw [max_eq_right (by linarith only [hsign h] : F ω-field K D ω-E ω≤0)] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => le_max_right _ _) (fun _ => remainder_bound he)
  have he' : Continuous (fun q : Dual n × Space n => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hl := (ht.mul hf).const_add 1
  rw [zero_mul,add_zero] at hl
  have hb : Tendsto (fun j => nu (S j) 0 ω (Z j)) atTop (𝓝 (nu K 0 ω x)) :=
    (he'.tendsto _).comp (hw.prodMk_nhds hZ)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hb.eventually_lt hl h] with j hj
  have hv : violation (S j) (Z j) (d j) (field (S j) D) ω=0 :=
    max_eq_right (sub_nonpos.mpr ((div_le_iff₀ (hd j)).mpr (by linarith only [hj])))
  rw [remainder,hv]
  exact (max_eq_right (sub_nonpos.mpr ((sub_nonpos.mpr (le_max_right _ _)).trans he))).symm

theorem obstacle_integrable [Nontrivial (Space n)] (hs : PR.Solid C) (hz : 0∈interior C)
    (hf : Integrable F (σ n)) (x : Space n) (δ : ℝ) :
    Integrable (violation C x δ F) (σ n) := by
  have hi : Integrable (fun ω => nu C 0 ω x) (σ n) := by
    refine ((YK.move_mem hs hz 0 x).integrable (by norm_num)).congr ?_
    exact Eventually.of_forall fun ω => zero_add _
  exact (((hi.sub (integrable_const 1)).div_const δ).sub hf).pos_part

end Planar.IAC
