import YKNormal
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YK
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β k₀ δ ε M : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F G : Dir n → ℝ} {ω : Dir n} {p : Dual n}

theorem correction (ha : PR.Solid A) (hk : 0<k₀)
    (B : Set (Space n)) (x : Space n) (δ : ℝ) (ω : Dir n) :
    (supVal B (nu B 0 ω) - supVal (shell A x k₀) (nu B 0 ω))/δ =
      (supVal B (nu B 0 ω) - supVal A (nu B 0 ω))/δ -
        adjust B A ((k₀-1)/δ) (δ⁻¹ • x) ω := by
  rw [sup_shell ha hk,adjust,map_smul,smul_eq_mul]
  simp only [div_eq_mul_inv]
  ring

theorem adjust_int [Nontrivial (Space n)] (ha : PR.Solid A) (hz : 0∈interior A)
    (hb : PR.Solid B) (β : ℝ) (x : Space n) :
    MemLp (adjust A B β x) 2 (σ n) := by
  obtain ⟨_,M,hM,hK,_⟩ := (OQ.constant_near A).normals ha (fun _ => ha) hz
  obtain ⟨N,hN⟩ := (OQ.constant_near B).support_bound hb (fun _ => hb) hM
  obtain ⟨_,hB⟩ := hN.exists
  have ha₁ := (sup_cont hb.compact).measurable.comp_aemeasurable (nu_meas A 0)
  have ha₂ := (ContinuousLinearMap.apply ℝ ℝ x).continuous.measurable.comp_aemeasurable
    (nu_meas A 0)
  have hm : AEMeasurable (adjust A B β x) (σ n) :=
    (aemeasurable_const.mul ha₁).add ha₂
  refine (memLp_const (|β| * N+M*‖x‖)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hK] with ω hω
  rw [Real.norm_eq_abs]
  unfold adjust
  refine (abs_add_le _ _).trans (add_le_add ?_ (((nu A 0 ω).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hω (norm_nonneg _))))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB _ hω) (abs_nonneg _)

set_option maxHeartbeats 300000 in
theorem shift [Nontrivial (Space n)] (h : QC.Motion K S H d F)
    (hκ : ∀ j, 0<k j) (ha : Tendsto (fun j => (k j-1)/d j) atTop (𝓝 β))
    (hb : Tendsto (fun j => (d j)⁻¹ • Z j) atTop (𝓝 x)) :
    Tendsto (fun j => error 2 (S j) (shell (H j) (Z j) (k j)) (S j) 0 (d j)
      (F-move K β x)) atTop (𝓝 0) := by
  let a := fun j => (k j-1)/d j
  let b := fun j => (d j)⁻¹ • Z j
  let W := fun j => adjust (S j) (H j) (a j) (b j) - move K β x
  have h₁ := adjust_limit h.body h.interior h.left h.right h.first h.last ha hb
  have h₂ := (h.trace₁.add h₁).const_mul 2
  rw [zero_add,mul_zero] at h₂
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => pow_nonneg (abs_nonneg _) 2) ?_ h₂
  obtain ⟨_,_,hh⟩ := PC.inner h.body h.interior h.left h.first
  filter_upwards [hh] with j hj'
  have hj := hj'.1
  have hi := OR.integrable_loss (h.right j) (h.left j) (h.left j) hj (good_two h.square) (d j)
  have hm : Integrable (fun ω => (W j ω)^2) (σ n) :=
    OR.sq_int (good_two ((adjust_int (h.left j) hj (h.right j) (a j) (b j)).sub
      (move_mem h.body h.interior β x)))
  change _ ≤ 2*(error 2 (S j) (H j) (S j) 0 (d j) F + ∫ ω, (W j ω)^2 ∂σ n)
  unfold error
  rw [←integral_add hi hm,←integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((hi.add hm).const_mul _) ?_
  filter_upwards with ω
  dsimp only [OQ.loss,W,a,b,Pi.sub_apply]
  rw [correction (h.right j) (hκ j),sq_abs,sq_abs]
  generalize (supVal (S j) (nu (S j) 0 ω) - supVal (H j) (nu (S j) 0 ω))/d j = t
  generalize adjust (S j) (H j) ((k j-1)/d j) ((d j)⁻¹ • Z j) ω = y
  linarith only [sq_nonneg (t-F ω+(y-move K β x ω))]

end Planar.YK
