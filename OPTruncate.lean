import OPNudge
import OPAnchor
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}
open NJ
local notation "Ipos" => Ioi (0:ℝ)
variable {ω : Dir n}

open JS LV
variable {w : Space n}

variable {X : Space n → Space n} {G : Set (Space n)} {M : ℝ}


theorem truncate {a b t : ℝ} (ha : |a|≤1) (ht : 2*a=δ*t) (hd : 0<δ) :
    a^2 ≤ δ*|t-b|+δ^2*b^2 := by
  have h₁ : a * (δ*(t-b)) ≤ δ*|t-b| := by
    have h := mul_le_mul_of_nonneg_right ha (abs_nonneg (δ*(t-b)))
    rw [one_mul] at h
    rw [← abs_of_pos hd,← abs_mul]
    rw [abs_of_pos hd]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans h)
  have h₂ : a*(2*a)=a*(δ*t) := congrArg (fun s => a*s) ht
  linarith only [h₁,h₂,sq_nonneg (a-δ*b),sq_nonneg (δ*b),sq_nonneg a]

theorem square_support (ha : PR.Solid A) (hc : PR.Solid C)
    (h : Padded A B C z w r R) (hp : Touch (NJ.center C z) x p)
    (hδ : 0<δ) (hM : ‖p‖≤M) (y : Space n) :
    (supVal (blend A C z w) p-1)^2 ≤
      δ*|change A C w δ p - p y| + (δ*M)^2*‖y‖^2 := by
  have he : 2*(supVal (blend A C z w) p-1)=δ*change A C w δ p := by
    rw [blend_support ha hc h hp,change,mul_div_cancel₀ _ hδ.ne']
  have hh := truncate (b:=p y) (ray_compare h.pair hp).1 he hδ
  refine hh.trans (add_le_add le_rfl ?_)
  rw [mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((p.le_opNorm y).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) _

end Planar.OP
