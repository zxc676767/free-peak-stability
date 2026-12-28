import LBTrans
import LBLaw
import VFShift

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

open scoped Pointwise
open HG
variable {x : E} {C A U R p : ℝ} {K L : Set E}

variable {l : ℝ}

theorem body_solid (hu : 0<u) (ht : 0<t) : Solid (slice u 0 t) := by
  refine ⟨compact ..,?_,by rw [body_vol hu ht];exact mul_pos (vol_pos hu) (pow_pos ht _)⟩
  intro q hq q' hq' α β ha hb he
  simpa only [← add_mul,he,one_mul] using mix ha hb he hq hq'

theorem shift_add (s τ y : ℝ) :
    T s (τ+y) = Real.exp (-s*τ) * (T (-s) τ+T s y) := by
  rw [V.Flat.time_shift,BP.high,add_comm]

theorem solve (hm : 0<m) (hA : 0<A) (hAB : m ≤ B-A) (hB : B≤U)
    (ha : |A-p*(d+A)| ≤ r) (hb : |B-p*(d+B)| ≤ r)
    (hr : 2*r/m ≤ 1/2) (hr' : (2+4*U/m)*r ≤ 1) :
    |d| ≤ (2+4*U/m)*r ∧ m/(U+1) ≤ 1-(d+A)/(d+B) := by
  have h₀ := (abs_nonneg _).trans ha
  rw [abs_le] at ha hb
  have hx : |1-p| ≤ 2*r/m := by
    rw [le_div_iff₀ hm]
    apply (mul_le_mul_of_nonneg_left hAB (abs_nonneg _)).trans
    rw [← abs_of_pos (hm.trans_le hAB),← abs_mul,abs_le]
    constructor <;> linarith only [ha,hb]
  rw [abs_le] at hx
  have h₁ : 1/2≤p := by linarith
  have ht : |d|≤(2+4*U/m)*r := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<1/2)
    refine (mul_le_mul_of_nonneg_right h₁ (abs_nonneg d)).trans ?_
    rw [← abs_of_pos (show 0<p by linarith),← abs_mul,abs_le]
    have he := mul_le_mul_of_nonneg_left hx.2 hA.le
    have hf := mul_le_mul_of_nonneg_left hx.1 hA.le
    have hg := mul_le_mul_of_nonneg_right (show A≤U by linarith)
      (show 0≤2*r/m by positivity)
    simp only [div_eq_mul_inv] at he hf hg ⊢
    constructor <;> linarith only [ha,he,hf,hg]
  refine ⟨ht,?_⟩
  have hp : 0<d+B := by
    have h : 0 < p*(d+B) := by
      have h := (div_le_iff₀ hm).mp hr
      linarith
    exact pos_of_mul_pos_right h (by linarith)
  rw [show 1-(d+A)/(d+B)=(d+B-(d+A))/(d+B) by rw [sub_div,div_self hp.ne']]
  have hle : d+B≤U+1 := by linarith only [hB,ht,hr',le_abs_self d]
  exact (div_le_div_of_nonneg_left hm.le hp hle).trans
    (div_le_div_of_nonneg_right (by linarith only [hAB]) hp.le)

def scale (u : ℝ) (K : Set E) := Real.sqrt (volume.real K / V₀ u)

theorem root_error (hu : 0<u) (hK : Solid K) (hl : 0<l) (ht : l≤t) (hr : 0<r)
    (he : delta (slice u 0 t) (shell K z r) ≤ d) :
    |t-scale u K*r| ≤ d/(V₀ u*l) := by
  have hp := vol_pos hu
  have hs : scale u K ^ 2 = volume.real K / V₀ u :=
    Real.sq_sqrt (div_pos hK.pos hp).le
  have hv := (volume_delta (compact u 0 t) (shell_compact hK z r)).trans he
  rw [body_vol hu (hl.trans_le ht),shell_vol K z hr.le] at hv
  have h : l ≤ t+scale u K*r := ht.trans (le_add_of_nonneg_right
    (mul_nonneg (Real.sqrt_nonneg _) hr.le))
  rw [le_div_iff₀ (mul_pos hp hl),mul_comm (V₀ u),← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (abs_nonneg _)) hp.le).trans
  rw [← abs_of_pos (hl.trans_le h),← abs_mul,← abs_of_pos hp,← abs_mul,
    mul_comm (t-scale u K*r),← sq_sub_sq,mul_pow,hs]
  rw [show (t^2-volume.real K/V₀ u*r^2)*V₀ u=V₀ u*t^2-r^2*volume.real K by field_simp;ring]
  exact hv

end Planar.LB
