import LVSquares
import LVPair

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}

open LJ
variable {S : Base n} {K : ℝ≥0} {F : Space n → Space n}
  {u w : Space n} {R D P : ℝ}

def disp (X : Space n → Space n) (w x : Space n) := X x - x - w

theorem Transport.lip (h : Transport A C X Y) (w : Space n) :
    LipschitzWith (2+1+0) (disp X w) :=
  (h.lx.sub LipschitzWith.id).sub (LipschitzWith.const w)

theorem Transport.derivative (h : Transport A C X Y) (w : Space n) :
    ∀ᵐ x, ‖fderiv ℝ (disp X w) x‖ = gap X x := by
  filter_upwards [h.lx.ae_differentiableAt (μ:=volume)] with x hx
  have hd := (hx.hasFDerivAt.sub (hasFDerivAt_id (𝕜:=ℝ) x)).sub_const w
  exact congrArg norm hd.fderiv

theorem square_scalar {m z v d p ε : ℝ} (hm : 1 ≤ m)
    (hz : 0 ≤ z) (he : 0 ≤ ε)
    (h₁ : m*z ≤ p*(2*Real.sqrt ε)) (h₂ : m*d ≤ 2*ε)
    (h₃ : v ≤ 4*z^2 + 4*p^2*d) :
    m*v ≤ 24*p^2*ε := by
  have hm' := zero_le_one.trans hm
  have hsq := pow_le_pow_left₀ (mul_nonneg hm' hz) h₁ 2
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt he] at hsq
  have ht : m*z^2 ≤ m^2*z^2 := mul_le_mul_of_nonneg_right
    (by nlinarith only [hm]) (sq_nonneg z)
  linarith only [hsq,ht,mul_le_mul_of_nonneg_left h₃ hm',
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg p)]

theorem Transport.movement (h : Transport A C X Y) (hn : 0<n)
    (hv : 1≤volume.real C) (hv' : volume.real C≤2)
    (hR : 0<R) (hc : C ⊆ closedBall 0 R) :
    ∃ w, (∫ x in C, ‖disp X w x‖) ≤ (2*R*2^n)*(2*Real.sqrt (volume.real C-1)) ∧
      (∫ x in C, ‖disp X w x‖^2) ≤ 24*(2*R*2^n)^2*(volume.real C-1) := by
  let T : Base n := ⟨C,h.c.compact,h.c.convex,h.c.pos⟩
  have hF : LipschitzWith (2+1) (fun x => X x-x) := h.lx.sub LipschitzWith.id
  have hu : (∫ x in C, ‖fderiv ℝ (fun x => X x-x) x‖) ≤
      2*Real.sqrt (volume.real C-1) := by
    refine le_trans (le_of_eq ?_) (energy h.c.compact hv' h.lx h.ly h.sum h.symm h.cut)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s:=C)
      (h.lx.ae_differentiableAt (μ:=volume))] with x hx
    exact congrArg norm (hx.hasFDerivAt.sub (hasFDerivAt_id (𝕜:=ℝ) x)).fderiv
  obtain ⟨w,hw⟩ := LQ.poincare (S:=T) hR hc hF
  have h₁ : (∫ x in C, ‖disp X w x‖) ≤ (2*R*2^n)*(2*Real.sqrt (volume.real C-1)) :=
    hw.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  refine ⟨w,h₁,?_⟩
  have h₂ : (∫ x in C, ‖fderiv ℝ (disp X w) x‖^2) ≤ 2*(volume.real C-1) := by
    refine le_trans (le_of_eq ?_) h.square.2
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s:=C) (h.derivative w)] with x hx
    rw [hx]
  let i : Fin n := ⟨0,hn⟩
  have hs := poincare_sq (S:=T) hR hc (h.lip w)
    ((EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i)
  rw [← normalized T] at h₁ h₂ ⊢
  exact square_scalar hv (integral_nonneg (fun _ => norm_nonneg _))
    (sub_nonneg.mpr hv) h₁ h₂ hs

end Planar.LV

