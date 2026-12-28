import TLConditional
import MTPrimitive
import BLIdentify

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

/-- Right derivative of the powered radius, without the reference weight. -/
def slopeN (n : ℕ) (R : ℝ → ℝ) (t : ℝ) := n * R t ^ (n-1) * MT.rd R t

/-- The manuscript's likelihood ratio, extended by zero off the open radial interval. -/
def ell (n : ℕ) (s : ℝ) (R : ℝ → ℝ) (t : ℝ) :=
  if t ∈ BP.interval s then moment n (T s) 0 * (R t/t)^(n-1) * MT.rd R t else 0

theorem slopeN_nn (hr : MT.Adm (BP.interval s) R) (ht : t ∈ BP.interval s) :
    0 ≤ slopeN n R t :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hr.nn _ ht) _))
    (hr.rd_nn (MT.domain s) ht)

theorem ell_nn (hr : MT.Adm (BP.interval s) R) (hs : 0 < 1+(n:ℝ)*s) (x : ℝ) :
    0 ≤ ell n s R x := by
  rw [ell]
  split
  next hx => exact mul_nonneg (mul_nonneg (mass_pos (T_arc s) hs).le
    (pow_nonneg (div_nonneg (hr.nn _ hx) hx.1.le) _)) (hr.rd_nn (MT.domain s) hx)
  exact le_rfl

theorem ell_anti (hr : MT.Adm (BP.interval s) R) (hs : 0 < 1+(n:ℝ)*s) :
    AntitoneOn (ell n s R) (BP.interval s) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|hxy
  · exact le_rfl
  have hp := (mass_pos (T_arc s) hs).le
  have hd := MT.domain s
  have he : R y/y ≤ R x/x := by
    rw [div_le_div_iff₀ hy.1 hx.1,mul_comm (R y),mul_comm (R x)]
    exact hr.ratio hd hx hy hxy
  rw [ell,ell,if_pos hx,if_pos hy]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (hr.nn _ hy) hy.1.le) he _) hp)
    (hr.rd_anti hd hx hy hxy.le) (hr.rd_nn hd hy)
    (mul_nonneg hp (pow_nonneg (div_nonneg (hr.nn _ hx) hx.1.le) _))

theorem ell_meas (hr : MT.Adm (BP.interval s) R) (hs : 0 < 1+(n:ℝ)*s) :
    Measurable (ell n s R) := by
  apply measurable_of_restrict_of_restrict_compl (interval_meas s)
  · exact Antitone.measurable fun x y hxy => ell_anti hr hs x.2 y.2 hxy
  have h : (BP.interval s)ᶜ.restrict (ell n s R) = fun _ => 0 := by
    funext x; exact if_neg x.2
  rw [h]
  exact measurable_const

theorem ell_radial (hs : 0 < 1+(n:ℝ)*s) (ht : t ∈ BP.interval s) :
    ell n s R t * radial n s t = slopeN n R t := by
  rw [ell,if_pos ht,radial,slopeN,div_pow]
  have h := ref_mass hs
  have hp := ht.1
  field_simp
  linear_combination ((n:ℝ) * R t^(n-1) * MT.rd R t * t^(n-1)) * h

end Planar.JY
