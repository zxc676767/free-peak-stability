import JGTVSecant
import JSSecant

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

theorem secant_amp (hf : Law s f) (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hx : JS.Cross s u v (JS.profile s f) (JS.secant s u v f)) (z : Space n)
    (hk : 0<JS.slopeF s u v f) :
    amplitude f s (JS.offsetF s u v f)
      (M f*(scale s u v f)^n * volume.real (H s u v f z v)) ≤ JS.residual s u v f := by
  have hc : 0≤JS.offsetF s u v f := JS.offset_nn hx.first hx.left hx.right hk
  rw [scale_pow hf hn,(H_unit hf hn hx.left hx.right hk z).2,mul_one]
  apply setIntegral_mono_on (amplitude_int hf hs hc _)
    (JS.weight_int hs hx.first hx.second) measurableSet_Ioi
  intro x hx'
  have he : V.lift f x-(JS.slopeF s u v f)^n*weight n s (JS.offsetF s u v f) x =
      -JS.diff n (JS.profile s f) (JS.secant s u v f) x := by
    rw [V.lift,CX.p,JS.profile_tilt hf hn x hx',weight,JS.diff,JS.secant,JS.model,mul_pow]
    ring
  rw [he,abs_neg]
  exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

theorem secant_transfer (hf : Law s f) (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hx : JS.Cross s u v (JS.profile s f) (JS.secant s u v f)) (z : Space n)
    (hk : 0<JS.slopeF s u v f)
    (h₁ : JS.offsetF s u v f ≤ 1/4) (h₂ : -s*JS.offsetF s u v f ≤ 1/2)
    (h₃ : JS.offsetF s u v f ≤ T s v) {ε : ℝ} (he : JS.residual s u v f ≤ ε) :
    FP.dist s f ≤ ε + (1+ε)/mass n s 0 *
      allowance n s (T s u) (T s v) (JS.offsetF s u v f) (discrepancy s u v f z) := by
  have hc := JS.offset_nn hx.first hx.left hx.right hk
  have hd : discrepancy s u v f z ≤
      discrepancy s u v f z * volume.real (H s u v f z v) := by
    rw [(H_unit hf hn hx.left hx.right hk z).2,mul_one]
  exact uniform hf hn hs (scale_pos hf hk) hc h₁ h₂ h₃ z (MT.T_mem _ hx.left)
    (MT.T_mem _ (hx.left.trans hx.right)) (T_strict s hx.right) hd
    ((secant_amp hf hn hs hx z hk).trans he)

end Planar.JGTV
