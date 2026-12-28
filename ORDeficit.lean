import ORCentering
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

variable [Nontrivial (Space n)]

theorem radial_bill (hn : 0<n) (h : Pair A B C)
    {r R D : ℝ} (hr : 0<r) (ha : closedBall 0 r ⊆ A) (hb : closedBall 0 r ⊆ B)
    (hc : closedBall 0 r ⊆ C) (hR : 0<R) (hR' : C ⊆ closedBall 0 R)
    (ha' : volume.real A=1) (hb' : volume.real B=1)
    (hd : volume.real C-1 ≤ D*(d/2)^2) (hp : 0<d) (hf : Good 2 F)
    (he : error 2 C A B 0 d F≤1) :
    (∫ ω : Dir n, OP.loss A B C ω.1 ∂σ n) ≤
      ((2*n*D+R^n*(2*penalty n)*(2*(1+∫ ω, F ω^2 ∂σ n)))/r^n)*(d/2)^2 := by
  have h₁ := integrable_loss h.a h.b h.c h.c0 hf d
  have h₂ := sq_int hf
  let G := fun ω => (d/2)^2 * 2 * (OQ.loss 2 C A B 0 d F ω + F ω^2)
  have hi : Integrable G (σ n) := (h₁.add h₂).const_mul _
  refine loss_global hn h hr ha hb hc hR hR' ha'.ge hb'.ge hd hi ?_ ?_
  · filter_upwards [sphere_touch h.c h.c0] with ω hω
    let g := (supVal B (nu C 0 ω)-supVal A (nu C 0 ω))/d
    have hh := sup_midpoint h.a h.b h.c h.mid (nu C 0 ω)
    rw [hω.support] at hh
    have hu : supVal A (nu C 0 ω)-1 = -(d/2)*g := by
      unfold g
      field_simp
      linarith only [congrArg (fun y : ℝ => y*d) hh]
    rw [hu,mul_pow,neg_sq]
    change (d/2)^2*g^2≤(d/2)^2*2*(|g-F ω|^2+F ω^2)
    rw [sq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (g-2*F ω)]) (sq_nonneg _)
  unfold G
  rw [integral_const_mul,integral_add h₁ h₂,mul_comm (2*(_+_)) ((d/2)^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by norm_num)) (sq_nonneg _)

end Planar.OR
