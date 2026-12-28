import JWRay
import JWSigned

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
def rayCost (c d : ℝ) (l : ℝ → ℝ) :=
  ∫ r, R 2 r * excess c d (l r) ∂unit

variable {l : ℝ → ℝ} {d β : ℝ}

theorem zero_minus (hl : Ray l) (hy : 0 < y) (hz : 0 < z)
    (ty : tail3 y = 3*(1-(-c))) (tz : tail2 z = 1-(-c)) :
    -mass2 z*d ≤ rayCost c d l := by
  let A := l (min 1 (z/y)) / min 1 (z/y)
  have h1 := (sign_int 2 c z).mul_const d
  have h2 := (sign_int 3 c z).mul_const (2*A)
  have hh := sign_means hz tz
  have eq : -mass2 z*d =
      ∫ r, signTerm 2 c z r * d - signTerm 3 c z r * (2*A) ∂unit := by
    rw [integral_sub h1 h2,integral_mul_const,integral_mul_const,hh.1,hh.2,zero_mul,sub_zero]
  rw [eq]
  apply integral_mono_ae (h1.sub h2) (hl.integral c d)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
  have hp := (neg_le_abs _).trans (price (z/r) d (l r))
  have hv : (1-2*cdf 3 (z/r)-c)*l r ≤ (1-2*cdf 3 (z/r)-c)*(r*A) :=
    pivot hl.slope hy hz ty hr
  change signTerm 2 c z r * d - signTerm 3 c z r * (2*A) ≤ R 2 r * excess c d (l r)
  unfold signTerm excess
  norm_num [R]
  linarith only [mul_le_mul_of_nonneg_left hp hr.1.le, mul_le_mul_of_nonneg_left hv hr.1.le]

theorem zero_face_bound (hl : Ray l) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (tx : tail3 x = 3*(1-c)) (ty : tail3 y = 3*(1-(-c))) (tz : tail2 z = 1-(-c))
    (hb : -mass2 z ≤ β) (hb' : β ≤ mass3 x) :
    β*d ≤ rayCost c d l := by
  rcases le_total 0 d with hd|hd
  · have hi := (R_int 2).mul_const (β*d)
    have h : β*d = ∫ r, R 2 r * (β*d) ∂unit := by
      rw [integral_mul_const,R_mass (by decide : 0 < 2),one_mul]
    rw [h]
    apply integral_mono_ae hi (hl.integral c d)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
    apply mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hb' hd).trans (plus_bound hx tx))
    have h0 := hr.1
    unfold R;positivity
  exact (mul_le_mul_of_nonpos_right hb hd).trans (zero_minus hl hy hz ty tz)
end Planar.JW
