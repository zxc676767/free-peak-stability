import ORCollapse
import ORSquare
import ORIntegral
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
open OP
variable [Nontrivial (Space n)]
variable {W : ℕ → Set (Space n)} {κ M : ℝ} {F : Dir n → ℝ}

theorem transfer_bound {d : ℝ}
    (hk : 0<κ) (hi : κ≤t) (hi' : κ≤1-t)
    (hp : Pair A B C) (hq : D=ON.segment A B t)
    (hD : PR.Solid D) (hd₀ : 0∈interior D)
    (hf : Good 2 F) (hd : 0<d) (he : 0<ε)
    (hcost : (∫ ω : Dir n, OP.loss A B C ω.1 ∂σ n) ≤ M*d^2)
    (hl : ∀ᵐ ω : Dir n ∂σ n, OP.loss A B C ω.1 ≤ ε)
    (hr : ∀ᵐ ω : Dir n ∂σ n, |weight C D ω.1-1|≤ε) :
    OQ.error 2 D A B 0 d F ≤ 3*(1/κ^2+1/κ)^2*ε*M +
      3*(1/κ)^2*OQ.error 2 C A B 0 d F + 3*ε^2*(∫ ω, F ω^2 ∂σ n) := by
  let a := 3*(1/κ^2+1/κ)^2*ε
  let b := 3*(1/κ)^2
  let g := 3*ε^2
  have h₁ : Integrable (fun ω : Dir n => a*OP.loss A B C ω.1/d^2) (σ n) :=
    ((OP.sphere_loss hp).const_mul a).div_const _
  have h₂ : Integrable (fun ω => b*OQ.loss 2 C A B 0 d F ω) (σ n) :=
    (integrable_loss hp.a hp.b hp.c hp.c0 hf d).const_mul b
  have h₃ : Integrable (fun ω => g*F ω^2) (σ n) := (sq_int hf).const_mul g
  have hi₁ : Integrable (fun ω : Dir n => a*OP.loss A B C ω.1/d^2 +
      b*OQ.loss 2 C A B 0 d F ω) (σ n) := h₁.add h₂
  have hu : (∫ ω, OQ.loss 2 D A B 0 d F ω ∂σ n) ≤
      ∫ ω : Dir n, a*OP.loss A B C ω.1/d^2 + b*OQ.loss 2 C A B 0 d F ω +
        g*F ω^2 ∂σ n := by
    apply integral_mono_ae (integrable_loss hp.a hp.b hD hd₀ hf d) (hi₁.add h₃)
    filter_upwards [OP.sphere_touch hp.c hp.c0, OP.sphere_touch hD hd₀, hl, hr] with ω hω hω' hl' hr'
    obtain ⟨ht₁,ht₂⟩ := geometric hk hi hi' hp hq hD hd₀ hω hω'
    exact small_square (f:=F ω) hd ht₂ (OP.loss_pos hp hω) hl'
      (weight_pos hp.c hp.c0 hD hd₀ hω.nz).le ht₁ hr'
  rw [integral_add hi₁ h₃,integral_add h₁ h₂,integral_div,integral_const_mul,
    integral_const_mul,integral_const_mul] at hu
  refine hu.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [div_le_iff₀ (sq_pos_of_pos hd)]
  change a*_≤a*M*d^2
  rw [mul_assoc a M]
  have hn : 0≤a := by unfold a; positivity
  exact mul_le_mul_of_nonneg_left hcost hn

end Planar.OR
