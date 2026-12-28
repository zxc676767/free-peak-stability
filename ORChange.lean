import ORAffine
import ORBound
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON
variable {k : ℕ} {ξ : Space (m+2)}

open OP
variable {M d g l z' : ℝ} {F : Dir n → ℝ}

theorem error_change [Nontrivial (Space n)]
    (ha : PR.Solid A) (hb : PR.Solid B) (hc : PR.Solid C)
    (hz : 0∈interior C) (hf : Good 2 F) (d a b : ℝ) :
    error 2 C A B 0 d F ≤
      3*error 2 C A B 0 d (fun ω => a*F ω+b) +
      3*(a-1)^2*(∫ ω, F ω^2 ∂σ n) + (σ n).real univ*(3*b^2) := by
  let G := fun ω => a*F ω+b
  have hF : MemLp F 2 (σ n) :=
    (memLp_two_iff_integrable_sq_norm hf.1.aestronglyMeasurable).mpr
      (by simpa only [Real.norm_eq_abs,zero_add] using hf.2 0)
  have hG : Good 2 G := good_two ((hF.const_mul a).add (memLp_const b))
  have h₁ := (integrable_loss ha hb hc hz hG d).const_mul 3
  have h₂ := (sq_int hf).const_mul (3*(a-1)^2)
  have h₃ := integrable_const (μ:=σ n) (3*b^2)
  have h₄ : Integrable (fun ω => 3*OQ.loss 2 C A B 0 d G ω + 3*(a-1)^2*F ω^2) (σ n) :=
    h₁.add h₂
  have hu : error 2 C A B 0 d F ≤ ∫ ω, 3*OQ.loss 2 C A B 0 d G ω +
      3*(a-1)^2*F ω^2 + 3*b^2 ∂σ n := by
    apply integral_mono_ae (integrable_loss ha hb hc hz hf d) (h₄.add h₃)
    filter_upwards with ω
    let g := (supVal B (nu C 0 ω)-supVal A (nu C 0 ω))/d
    have ht := three (g-G ω) ((a-1)*F ω) b
    rw [show g-G ω+(a-1)*F ω+b=g-F ω by unfold G;ring] at ht
    change |g-F ω|^2 ≤ 3*|g-G ω|^2 + _ + _
    rw [sq_abs,sq_abs]
    dsimp only
    linarith only [ht]
  rw [integral_add h₄ h₃,integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    integral_const,smul_eq_mul] at hu
  exact hu

theorem change_limit [Nontrivial (Space n)]
    {α β : ℕ → ℝ} (h₁ : Tendsto α atTop (𝓝 1)) (h₂ : Tendsto β atTop (𝓝 0))
    (ha : ∀ j, PR.Solid (U j)) (hb : ∀ j, PR.Solid (V j))
    (hc : ∀ j, PR.Solid (L j)) (hz : ∀ᶠ j in atTop, 0∈interior (L j))
    (hf : Good 2 F)
    (hl : Tendsto (fun j => error 2 (L j) (U j) (V j) 0 (δ j) (fun ω => α j*F ω+β j))
      atTop (𝓝 0)) :
    Tendsto (fun j => error 2 (L j) (U j) (V j) 0 (δ j) F) atTop (𝓝 0) := by
  have hh := ((hl.const_mul 3).add ((((h₁.sub_const 1).pow 2).const_mul 3).mul_const
    (∫ ω, F ω^2 ∂σ n))).add (((h₂.pow 2).const_mul 3).const_mul ((σ n).real univ))
  simp only [mul_zero,sub_self,zero_pow (by decide : 2≠0),zero_mul,add_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (hz.mono fun j hj => error_change (ha j) (hb j) (hc j) hj hf _ _ _)

end Planar.OR
