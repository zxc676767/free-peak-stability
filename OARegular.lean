import OABounds
import OADiagonal
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension KL.Plane
variable {A B C P J : Set (Space 2)} {t : ℝ}
open KG
variable {e : E ≃L[ℝ] Space 2} {p q : E} {δ D W R : ℝ}

def Bound (R D : ℝ) (A B : Set (Space 2)) (δ : ℝ) :=
  PR.Solid A ∧ PR.Solid B ∧ volume.real A=1 ∧ volume.real B=1 ∧
  JS.mix A B (1/2) ⊆ closedBall 0 R ∧ volume.real (JS.mix A B (1/2)) ≤ 2 ∧
  0<δ ∧ volume.real (JS.mix A B (1/2))-1≤D*δ^2

theorem mid (ha : volume.real A=1) (hb : volume.real B=1) :
    mixed A B-1 = 2*(volume.real (JS.mix A B (1/2))-1) := by
  have h : volume.real ((1/2:ℝ) • (A+B)) = (1/2:ℝ)^2*volume.real (A+B) := by
    simpa [BL.shell] using BL.shell_vol (A+B) (0:Space 2) (by norm_num : (0:ℝ)≤1/2)
  rw [JS.mix,show (1:ℝ)-1/2=1/2 by norm_num,← smul_add,h,mixed,ha,hb]
  ring

theorem dilate (hA : PR.Solid A) (hB : PR.Solid B) (e : E ≃L[ℝ] Space 2) (δ : ℝ)
    (ht : 0<t) (p : E) :
    residual e A B δ (t • p)=t*residual e A B δ p := by
  rw [residual,residual,scale ((LH.body hA).pre e) ht,scale ((LH.body hB).pre e) ht]
  ring

theorem regular (he : MeasurePreserving e volume volume) (hD : 0<D) (R : ℝ) :
    ∃ M : ℝ, 0<M ∧ ∀ A B δ, Bound R D A B δ → Regular M (residual e A B δ) := by
  obtain ⟨J,hJ⟩ := reads_ball (p:=0) he (by simp)
  let W := 2*(‖e.symm.toContinuousLinearMap‖ * (4*R))
  let M := 16*D*(W^2+2*spanSize (e ⁻¹' J))
  have hm : 0≤M := by
    have := span_nn (hJ.1.pre e)
    unfold M
    positivity
  refine ⟨M+1,by positivity,?_⟩
  rintro A B δ ⟨hA,hB,ha,hb,hc,hv,hδ,hd⟩
  constructor
  · simp [residual,at_zero ((LH.body hA).pre e),at_zero ((LH.body hB).pre e)]
  intro r hr x y hx hy
  have hh (z : E) (hz : ‖z‖≤r) : ‖r⁻¹ • z‖≤1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hr,mul_one]
    exact hz
  have hu : mixed A B ≤ 3 := by linarith only [mid ha hb,hv]
  have hi : mixed A B-1 ≤ 2*D*δ^2 := by linarith only [mid ha hb,hd]
  have hl : (residual e A B δ (r⁻¹ • x)-residual e A B δ (r⁻¹ • y))^2 ≤
      M*‖r⁻¹ • x-r⁻¹ • y‖ :=
    holder he hJ hA hB ha hb hu hδ hi (mid_span e hA hB hc) (hh x hx) (hh y hy)
  rw [dilate hA hB _ _ (inv_pos.mpr hr),dilate hA hB _ _ (inv_pos.mpr hr),
    ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at hl
  field_simp at hl
  rw [div_le_div_iff₀ (by positivity) hr] at hl
  apply le_of_mul_le_mul_right _ hr
  linarith only [hl,mul_nonneg (sq_nonneg r) (norm_nonneg (x-y))]

end Planar.OA
