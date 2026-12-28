import OPResidual
import OPCover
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


variable {A B C : ℕ → Set (Space n)} {X Y : ℕ → Space n → Space n}
  {δ : ℕ → ℝ} {w : ℕ → Space n} {V : Velocity n} {W : Edge n}
  {P : ℕ → ℝ≥0} {D' : ℝ}
variable {G : ℕ → Set (Space n)}



theorem residual_L2 [Nontrivial (Space n)]
    (h : ∀ j, Transport (A j) (C j) (X j) (Y j))
    (hg : ∀ j, Tight (B j) (C j) (G j) (Y j))
    (hδ : ∀ j, 0<δ j) (hd : Tendsto δ atTop (𝓝 0))
    (he : ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2)
    (hF : Family K C (fun j => scaled (X j) (w j) (δ j)) V P D')
    (hm : ∀ j, C j=mid (A j) (B j))
    (hr : 0<r) (hR : 0<R) (hc : ∀ j, C j ⊆ closedBall 0 R)
    (hp : ∀ᶠ j in atTop, Padded (A j) (B j) (C j) z (w j) r (R+‖z‖)) :
    (∀ᶠ j in atTop, Integrable
      (fun ω => (residue (A j) (C j) z (w j) (δ j) (X j) ω)^2) (σ n)) ∧
    Tendsto (fun j => ∫ ω, (residue (A j) (C j) z (w j) (δ j) (X j) ω)^2 ∂σ n)
      atTop (𝓝 0) := by
  let T := residualCost n r R D
  let f := fun j ω => (residue (A j) (C j) z (w j) (δ j) (X j) ω)^2
  have hb (t : ℝ) (ht : 0<t) : ∀ᶠ j in atTop,
      Integrable (f j) (σ n) ∧ (∫ ω, f j ω ∂σ n) ≤ T*t := by
    filter_upwards [hp,available h hg hδ hd he hF ht] with j hj hj'
    exact residual_estimate (h j) (hg j) (hm j) hR (hc j) hr hj (hδ j) (he j) ht hj'
  refine ⟨(hb 1 zero_lt_one).mono fun _ hj => hj.1,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  let t := ε/(|T|+1)
  have ht : 0<t := by unfold t;positivity
  filter_upwards [hb t ht] with j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact hj.2.trans_lt ((mul_lt_mul_of_pos_right
    (lt_add_of_le_of_pos (le_abs_self T) zero_lt_one) ht).trans_eq
      (mul_div_cancel₀ ε (by positivity : |T|+1≠0)))

end Planar.OP
