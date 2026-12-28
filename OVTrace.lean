import OVBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OV
open Dimension ND NP NJ OQ OR OP
variable {n : ℕ} {A B C K : Set (Space n)} {r R d D k ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ : ℕ → ℝ} {ω : Dir n} {F : Dir n → ℝ}

theorem transfer {X Y I : ℕ → ℝ} {M : ℝ} (hd : ∀ j, 0<δ j)
    (hn : ∀ j, 0≤Y j) (hm : 0<M)
    (hi : ∀ᶠ j in atTop, I j ≤ M*(δ j/2)^2)
    (h : ∀ ε>0, ∀ᶠ j in atTop, (δ j)^2*Y j ≤ 2*(δ j)^2*X j+2*ε*I j)
    (ht : Tendsto X atTop (𝓝 0)) : Tendsto Y atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  have hp := div_pos he hm
  filter_upwards [hi,h _ hp,ht.eventually_lt_const (show 0<e/4 by positivity)] with j h₁ h₂ h₃
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hn j)]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (δ j))
  have h₄ := mul_le_mul_of_nonneg_left h₁ (mul_pos (by norm_num : (0:ℝ)<2) hp).le
  have h₅ : 2*(e/M)*(M*(δ j/2)^2) = e*(δ j)^2/2 := by field_simp;ring
  rw [h₅] at h₄
  linarith only [h₂,h₄,mul_lt_mul_of_pos_left h₃ (sq_pos_of_pos (hd j))]

variable [Nontrivial (Space n)]

theorem trace_iff (hx : PR.Solid K) (hz : 0∈interior K)
    (hS : Near K U) (hT : Near K V) (hC : Near K L)
    (hp : ∀ᶠ j in atTop, Pair (U j) (V j) (L j))
    (hf : MemLp F 2 (σ n)) (hd : ∀ j, 0<δ j)
    (hb : ∃ M>0, ∀ᶠ j in atTop, budget (U j) (V j) (L j)≤M*(δ j/2)^2) :
    Tendsto (fun j => radialError (U j) (V j) (L j) (δ j) F) atTop (𝓝 0) ↔
    Tendsto (fun j => error 2 (L j) (U j) (V j) 0 (δ j) F) atTop (𝓝 0) := by
  obtain ⟨M,hM,hi⟩ := hb
  constructor
  · intro ht
    refine transfer hd (fun j => integral_nonneg (fun _ => sq_nonneg _)) hM hi ?_ ht
    intro ε he
    filter_upwards [hp,small hx hz hp hS hT hC he] with j h hl
    exact (compare h (hd j) hf hl).1
  intro ht
  refine transfer hd (fun j => integral_nonneg (fun _ => sq_nonneg _)) hM hi ?_ ht
  intro ε he
  filter_upwards [hp,small hx hz hp hS hT hC he] with j h hl
  exact (compare h (hd j) hf hl).2

/-- In an aligned family the step is half the denominator in both traces. -/
theorem radial_of_aligned (h : Aligned K U V L δ F) :
    Tendsto (fun j => radialError (U j) (V j) (L j) (2*δ j) F) atTop (𝓝 0) := by
  refine (trace_iff h.body h.center h.nearA h.nearB h.nearC h.pair h.square
    (δ:=fun j => 2*δ j) (fun j => mul_pos (by norm_num) (h.pos j)) ?_).mpr h.trace
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),budget] using h.quadratic

end Planar.OV
