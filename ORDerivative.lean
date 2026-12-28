import ORCentering
import OREstimate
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

open OP
variable {M d g l z' : ℝ} {F : Dir n → ℝ}

def drift (K : Set (Space n)) (F : Dir n → ℝ) := 2*((n/2*average K F)/((n:ℝ)^2))

theorem variation [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hz : 0∈interior K) (hu : volume.real K=1)
    (hc : ∀ j, PR.Solid (L j)) (hL : Near K L)
    (hp : ∀ᶠ j in atTop, Pair (U j) (V j) (L j))
    (hd : ∀ j, 0<δ j) (h₀ : Tendsto δ atTop (𝓝 0)) (hf : MemLp F 2 (σ n))
    (hl : Tendsto (fun j => error 2 (L j) (U j) (V j) 0 (δ j) F) atTop (𝓝 0))
    (hv : cancellation U V L δ) :
    Tendsto (fun j => (volRadius (V j)-volRadius (U j))/δ j) atTop (𝓝 (drift K F)) := by
  have hl' : Tendsto (fun j => error 2 (L j) (V j) (U j) 0 (δ j) (-F)) atTop (𝓝 0) := by
    simpa only [err_neg] using hl
  have hn' : average K (-F) = -average K F := by
    simp only [average,Pi.neg_apply,mul_neg,integral_neg]
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h₁ := cap hn hk hz hu hc hL hp hd h₀ hf.neg hl'
    (lt_add_of_pos_right _ (show 0<ε/4 by positivity))
  rw [hn'] at h₁
  have h₂ := cap hn hk hz hu hc hL (hp.mono fun _ hj => pair_swap hj) hd h₀ hf hl
    (lt_add_of_pos_right _ (show 0<ε/4 by positivity))
  unfold cancellation at hv
  filter_upwards [h₁,h₂,Metric.tendsto_nhds.mp hv (ε/2) (half_pos he)] with j hj hj' hj''
  rw [Real.dist_eq,sub_zero,abs_lt] at hj''
  rw [Real.dist_eq,drift,abs_lt]
  simp only [div_eq_mul_inv] at hj hj' hj'' ⊢
  constructor <;> linarith only [hj,hj',hj''.1,hj''.2]

theorem drift_zero (h : Aligned X S T H δ f) : drift X f=0 := by
  have hc (j) : PR.Solid (H j) := by
    rw [h.midpoint j]
    change PR.Solid (JS.mix _ _ _)
    rw [mid_segment]
    exact stable (h.left j) (h.right j) (by constructor <;> norm_num)
  have h₀ := h.scale.const_mul 2
  rw [mul_zero] at h₀
  have hv := variation (by omega : 0<m+2) h.body h.center h.unit hc h.nearC h.pair
    (fun j => mul_pos (by norm_num) (h.pos j)) h₀ h.square h.trace (aligned_cancel h)
  exact tendsto_nhds_unique hv (tendsto_const_nhds.congr' (Eventually.of_forall fun j => by
    dsimp only;rw [unit_radius (h.unitA j),unit_radius (h.unitB j),sub_self,zero_div]))

end Planar.OR
