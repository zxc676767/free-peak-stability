import KYDense
import Mathlib.Topology.MetricSpace.HausdorffDistance
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.KY
open Planar.JD Planar.JD.Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {S T : Set E} {m ε : ℝ}

def Near (S T : Set E) (ε : ℝ) := ∀ x ∈ S, ∃ y ∈ T, dist x y ≤ ε

theorem Near.applied (h : Near S T ε) {z : E →L[ℝ] ℝ} (hz : z ∈ bodyPolar T)
    {x} (hx : x ∈ S) : z x ≤ 1+ε*‖z‖ := by
  obtain ⟨y,hy,hxy⟩ := h _ hx
  rw [dist_eq_norm] at hxy
  have h₁ := (z.le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg _))
  rw [map_sub,Real.norm_eq_abs] at h₁
  linarith only [(abs_le.mp h₁).2,hz y hy]

/-- A single fixed inner ball controls the polars of all nearby bodies. -/
theorem Near.polar_norm (h : Near S T ε) (hm : 0 < m) (he : 0 ≤ ε) (hs : ε ≤ m/2)
    (hb : Metric.closedBall (0:E) m ⊆ S)
    {z : E →L[ℝ] ℝ} (hz : z ∈ bodyPolar T) : ‖z‖ ≤ 2/m := by
  have hn : ‖z‖ ≤ (1+ε*‖z‖)/m := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) (fun x hx => ?_)
    have h₁ := h.applied hz (hb (show m • x ∈ Metric.closedBall (0:E) m by
      simp [Metric.mem_closedBall,norm_smul,hx,abs_of_pos hm]))
    have h₂ := h.applied hz (hb (show -(m • x) ∈ Metric.closedBall (0:E) m by
      simp [Metric.mem_closedBall,norm_smul,hx,abs_of_pos hm]))
    simp only [map_neg,map_smul,smul_eq_mul] at h₁ h₂
    rw [Real.norm_eq_abs,le_div_iff₀ hm,mul_comm,← abs_of_pos hm,← abs_mul]
    exact abs_le'.mpr ⟨h₁,h₂⟩
  rw [le_div_iff₀ hm] at hn ⊢
  linarith only [hn,mul_le_mul_of_nonneg_right hs (norm_nonneg z)]

theorem Near.radius (h : Near S T ε) (he : 0 ≤ ε) (hc : Convex ℝ T) (hi : 0 ∈ interior T)
    (hn : ∀ z ∈ bodyPolar T, ‖z‖ ≤ 2/m)
    {r s : ℝ} {x : E} (hr : r • x ∈ S) (hp : 0 < s)
    (hs : s • x ∉ interior T) : r ≤ s+(ε*(2/m))*s := by
  obtain ⟨z,hz,h₁,_⟩ := touch hc hi hs
  have h₂ := h.applied hz hr
  simp only [map_smul,smul_eq_mul] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left (hn z hz) he
  have h₄ := mul_le_mul_of_nonneg_right h₂ hp.le
  linarith only [h₄,mul_le_mul_of_nonneg_right h₃ hp.le,
    congrArg (fun u : ℝ => r*u) h₁]

theorem radius_error (h : Near S T ε) (h' : Near T S ε)
    (hm : 0 < m) (he : 0 ≤ ε) (hs : ε ≤ m/2) (hb : Metric.closedBall (0:E) m ⊆ S)
    (hc : Convex ℝ S) (hi : 0 ∈ interior S)
    (hc' : Convex ℝ T) (hi' : 0 ∈ interior T)
    {r s M : ℝ} {x : E} (hr : 0 < r) (hr' : r • x ∈ S) (hr'' : r • x ∉ interior S)
    (ht : 0 < s) (ht' : s • x ∈ T) (ht'' : s • x ∉ interior T) (hrM : r ≤ M) :
    |s-r| ≤ (ε*(2/m))*M := by
  have h₁ := h.radius he hc' hi' (fun _ hz => h.polar_norm hm he hs hb hz) hr' ht ht''
  have h₀ : Near S S ε := fun x hx => ⟨x,hx,by simpa using he⟩
  have h₂ := h'.radius he hc hi (fun _ hz => h₀.polar_norm hm he hs hb hz) ht' hr hr''
  have hp : 0 ≤ ε*(2/m) := by positivity
  refine abs_le'.mpr ⟨?_,?_⟩
  · linarith only [h₂,mul_le_mul_of_nonneg_left hrM hp]
  · rcases le_total s r with hsr|hrs
    · linarith only [h₁,mul_le_mul_of_nonneg_left (hsr.trans hrM) hp]
    · exact le_trans (by linarith only [hrs] : -(s-r) ≤ 0) (mul_nonneg hp (hr.le.trans hrM))

end Planar.KY

