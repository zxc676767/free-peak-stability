import BEOLimit
import BEOInt
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEO
open Dimension NP NJ OP OQ
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}

structure Flow (K : Set (Space n)) (S : ℕ → Set (Space n)) (C : Set (Dir n))
    (M : ℕ → Set (Dir n)) : Prop where
  body : PR.Solid K
  center : 0∈interior K
  sets : ∀ j, PR.Solid (S j)
  origin : ∀ j, 0∈interior (S j)
  near : OQ.Near K S
  mask : NullMeasurableSet C (σ n)
  masks : ∀ j, NullMeasurableSet (M j) (σ n)
  marks : ∀ᵐ ω ∂σ n, ∀ᶠ j in atTop, (ω∈M j ↔ ω∈C)

structure Bounded (V : ℕ → Dir n → ℝ) : Prop where
  int : ∀ j, Integrable (V j) (σ n)
  dom : ∃ D : Dir n → ℝ, Integrable D (σ n) ∧ ∀ᵐ ω ∂σ n, ∀ j, |V j ω| ≤ D ω

theorem fixed (hf : Integrable F (σ n)) : Bounded (fun _ => F) :=
  ⟨fun _ => hf,fun ω => |F ω|,hf.abs,Eventually.of_forall fun _ _ => le_rfl⟩

theorem Flow.stable [Nontrivial (Space n)] (h : Flow K S C M)
    (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hv : Bounded V) (hz : ∀ᶠ j in atTop, ‖Z j‖ ≤ R) :
    Tendsto (fun j => fit s c (S j) (V j) (M j) (Z j).1 (Z j).2-
      fit s c K (V j) C (Z j).1 (Z j).2) atTop (𝓝 0) := by
  obtain ⟨D,hD,hv'⟩ := hv.dom
  obtain ⟨H,hH,hw⟩ := OR.bound_power h.body h.sets h.near (Eventually.of_forall h.origin)
  obtain ⟨hl,L,hL,ht,ht'⟩ := h.near.normals h.body h.sets h.center
  have hp := angular h.body h.center h.sets h.origin h.near
  have hw' : ∀ᵐ ω ∂σ n, power K ω ≤ H := by
    filter_upwards [hp] with ω hω
    exact le_of_tendsto hω (hw.mono fun _ hj => hj ω)
  let a := fun j (ω : Dir n) =>
    fee n s c (ω∈M j) (YJ.residual (S j) (V j) (Z j).1 (Z j).2 ω)
  let b := fun j (ω : Dir n) =>
    fee n s c (ω∈C) (YJ.residual K (V j) (Z j).1 (Z j).2 ω)
  have ha (j) : Integrable (a j) (σ n) :=
    fee_int (h.masks j) (residual_int (h.sets j) (h.origin j) (hv.int j) _ _) s c
  have hb (j) : Integrable (b j) (σ n) :=
    fee_int h.mask (residual_int h.body h.center (hv.int j) _ _) s c
  have he (j) : fit s c (S j) (V j) (M j) (Z j).1 (Z j).2-
      fit s c K (V j) C (Z j).1 (Z j).2 = ∫ ω, a j ω-b j ω ∂σ n :=
    (integral_sub (ha j) (hb j)).symm
  simp_rw [he]
  let W := fun ω => H*(D ω+(R+L*R))*cap n s c
  have hW : Integrable W (σ n) := ((hD.add (integrable_const _)).const_mul _).mul_const _
  have hc' := prices hn hs hc
  rw [←integral_zero (Dir n) ℝ (μ:=σ n)]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => W ω+W ω)
    (Eventually.of_forall fun j => ((ha j).sub (hb j)).1) ?_ (hW.add hW) ?_
  · filter_upwards [hz,hw,ht'] with j hj hu hvj
    filter_upwards [hv',ht,hvj,hw'] with ω hω h₁ h₂ h₃
    rw [Real.norm_eq_abs]
    exact (abs_sub ..).trans (add_le_add
      ((fee_bound hn hs hc _ _).trans (mul_le_mul_of_nonneg_right
        (residual_bound (h.sets j) (h.origin j) hL (hu ω) h₂ (hω j) hj)
        (hc'.1.le.trans hc'.2)))
      ((fee_bound hn hs hc _ _).trans (mul_le_mul_of_nonneg_right
        (residual_bound h.body h.center hL h₃ h₁ (hω j) hj)
        (hc'.1.le.trans hc'.2))))
  filter_upwards [hp,hl,hv',h.marks] with ω h₁ h₂ h₃ h₄
  have hg := (residual_limit (V:=V) (D:=D) h₁ h₂ (Eventually.of_forall h₃) hz).abs.mul_const
    (cap n s c)
  rw [abs_zero,zero_mul] at hg
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hg
  filter_upwards [h₄] with j hj
  simp only [Function.comp_apply,a,b,hj]
  exact fee_lip hn hs hc _ _ _

end Planar.BEO
