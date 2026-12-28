import JGTVMain
import JSNear

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

/-- Spatial slope of the secant. The n-th root of the peak is removed
because the JS profile encodes the lifted density. -/
def scale (s u v : ℝ) (f : Space n → ℝ) :=
  JS.slopeF s u v f / (M f)^(1/(n:ℝ))

def H (s u v : ℝ) (f : Space n → ℝ) (z : Space n) (y : ℝ) :=
  body s f (scale s u v f) (JS.offsetF s u v f) z (T s y)

def discrepancy (s u v : ℝ) (f : Space n → ℝ) (z : Space n) :=
  delta (H s u v f z u) (H s u v f z v)

theorem scale_pos (hf : Law s f) (hk : 0<JS.slopeF s u v f) : 0<scale s u v f :=
  div_pos hk (Real.rpow_pos_of_pos hf.M_eq.1 _)

theorem scale_pow (hf : Law s f) (hn : 0<n) (u v : ℝ) :
    M f*(scale s u v f)^n = (JS.slopeF s u v f)^n := by
  rw [scale,div_pow,one_div,Real.rpow_inv_natCast_pow hf.M_eq.1.le hn.ne',
    mul_div_cancel₀ _ hf.M_eq.1.ne']

theorem H_volume (hf : Law s f) (hn : 0<n) (hk : 0<JS.slopeF s u v f)
    (hc : 0≤JS.offsetF s u v f) (z : Space n) (hy : 0<y) :
    JS.secant s u v f y ^ n * volume.real (H s u v f z y) = JS.profile s f y ^ n := by
  have hk' := scale_pos hf hk
  have he := shell_body f hk' hc z (MT.T_mem s hy)
  have hp := mul_pos hk' (add_pos_of_pos_of_nonneg (T_pos s hy) hc)
  rw [JS.profile_pow hf hn,← BP.K_T,← he,shell_vol _ _ hp.le,
    JS.secant,JS.model,BP.high,mul_pow,mul_pow]
  unfold H
  rw [← scale_pow hf hn u v]
  ring

theorem H_unit (hf : Law s f) (hn : 0<n) (hu : 0<u) (hv : u<v)
    (hk : 0<JS.slopeF s u v f) (z : Space n) :
    volume.real (H s u v f z u)=1 ∧ volume.real (H s u v f z v)=1 := by
  have hF := JS.profile_arc hf hn
  have hx := JS.secant_cross hF hu hv hk
  have hc := JS.offset_nn hF hu hv hk
  have hl (y : ℝ) (hy : 0<y) (he : JS.profile s f y = JS.secant s u v f y) :
      volume.real (H s u v f z y)=1 := by
    have ht := H_volume hf hn hk hc z hy
    rw [← he] at ht
    apply mul_left_cancel₀ (pow_pos (hF.pos y hy) n).ne'
    rwa [mul_one]
  exact ⟨hl u hu hx.lo,hl v (hu.trans hv) hx.hi⟩

end Planar.JGTV
