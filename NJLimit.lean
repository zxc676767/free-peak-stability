import NJIdentify
import NJTransport
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

variable {U : ℕ → Set (Space n)} {H : ℕ → Space n → Space n}
   {V : Velocity n} {P : ℕ → ℝ≥0}

variable [Nontrivial (Space n)]

theorem Family.strong (h : Family K U H V P D) (hz : z∈_root_.interior K) :
    ∃ W : Edge n, IsTrace K z V W ∧
      Tendsto (fun j => ∫ ω, ‖trace (H j) (U j) z ω-W ω‖^2 ∂σ n)
        atTop (𝓝 0) := by
  obtain ⟨W,hW⟩ := h.trace_limit hz
  obtain ⟨m,hm,hl⟩ := radius_lower h.body hz
  have hD := h.pos
  have hp := coeff_pos n hm
  refine ⟨W,⟨m,hm,9*coeff n m*D,by positivity,?_⟩,hW⟩
  intro τ hτ hτ'
  have hl' (ω) : m ≤ radius K z ω - 2*τ := by linarith only [hτ',hl ω]
  obtain ⟨S,hs,hn,hi,hs'⟩ := shell_exists h.body hz hτ (fun ω => hm.le.trans (hl' ω))
  have hh := ((hW.const_mul τ).add_const (τ*(3*τ*coeff n m)*D)).add
    ((h.local_limit hs hn hi).const_mul (coeff n m))
  have hu := hh.const_mul 3
  rw [mul_zero,mul_zero,add_zero,zero_add] at hu
  have he := (h.center hz).and (h.radii hz hτ)
  obtain ⟨j,hj⟩ := he.exists
  have hb := mark_estimate h.body hz (h.solid j) hj.1 hs (h.lip j)
    hm hτ hl' hj.2 hs' (h.bd j) V W
  refine ⟨hb.1,hb.2.1,le_trans (ge_of_tendsto hu ?_) (le_of_eq (by ring))⟩
  filter_upwards [he] with k hk
  exact (mark_estimate h.body hz (h.solid k) hk.1 hs (h.lip k)
    hm hτ hl' hk.2 hs' (h.bd k) V W).2.2

end Planar.NJ

