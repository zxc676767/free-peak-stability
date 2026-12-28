import ORCovariant
import ORExcess
import ORIntegral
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

def adapt (a b t d : ℝ) (f : Dir n → ℝ) (ω : Dir n) :=
  a*b/lam a b t^2*f ω + (b-a)/lam a b t/d

theorem adapted_error {d : ℝ}
    (ha : PR.Solid A) (hb : PR.Solid B) (h₁ : 0<a) (h₂ : 0<b)
    (ht : t∈Ioo (0:ℝ) 1) (hz : 0∈interior (ON.segment A B (tilt a b t)))
    (F : Dir n → ℝ) :
    error 2 (ON.segment (a • A) (b • B) t) (a • A) (b • B) 0 d (adapt a b t d F) =
      (a*b/lam a b t^2)^2 * error 2 (ON.segment A B (tilt a b t)) A B 0 d F := by
  rw [error,error,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [scale_affine ha hb h₁ h₂ ht hz] with ω hω
  dsimp only at hω
  rw [OQ.loss,OQ.loss,adapt,hω,sq_abs,sq_abs]
  ring

variable {R : ℕ → Trial m}
theorem Recovery.trace_unit (h : Recovery X 0 2 f E δ R)
    (hx : PR.Solid X) (hz : 0∈interior X) (hu : volume.real X=1)
    (ht : t∈Ioo (0:ℝ) 1) :
    Tendsto (fun j => error 2 (ON.segment (unitBody (R j).A) (unitBody (R j).B) t)
      (unitBody (R j).A) (unitBody (R j).B) 0 (δ j)
      (adapt (multiplier (R j).A) (multiplier (R j).B) t (δ j) f))
      atTop (𝓝 0) := by
  have h₁ := fun j => (R j).G.H.left
  have h₂ := fun j => (R j).G.H.right
  have ha := multi_lim hx h₁ h.nearA hu
  have hb := multi_lim hx h₂ h.nearB hu
  obtain ⟨hl,_⟩ := tilt_lim ha hb t
  have hi := fun j => tilt_mem (multi_pos (h₁ j)) (multi_pos (h₂ j)) ht
  have hi' := fun j => Ioo_subset_Icc_self (hi j)
  have hn := h.nearA.interval h.nearB hx h₁ h₂ hi'
  have hc := centers hx hz (fun j => stable (h₁ j) (h₂ j) (hi' j)) hn
  have hh := ((((ha.mul hb).div (hl.pow 2) (by norm_num)).pow 2).mul (h.trace _ hi))
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hc] with j hj
  exact (adapted_error (h₁ j) (h₂ j) (multi_pos (h₁ j)) (multi_pos (h₂ j)) ht hj f).symm

end Planar.OR
