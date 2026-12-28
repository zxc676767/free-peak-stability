import VEquality
import VConstants

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε : ℝ} {f : Space n → ℝ}


def FlatScale (n : ℕ) (s : ℝ) :=
    Tendsto (fun c => loss n s c/c) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun c => gap n s c / c^(n+1)) (𝓝[>] 0) (𝓝 (coeff n s)) ∧
    Tendsto (fun c => dist n s c/c) (𝓝[>] 0) (𝓝 (peak n s))

def Compare (n : ℕ) (s : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ (f : Space n → ℝ) (c : ℝ), Law s f → 0 < c →
    BL.mean f = avg n (BP.high s c) →
    tv (lift f) (flat n s c)^3 ≤ C * loss n s c ^ 2 * (errorV s f - gap n s c)

theorem constant_pos (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) : 0 < constant n s :=
  mul_pos (peak_pos hn hs) (Real.rpow_pos_of_pos (coeff_pos hn hs) _)

theorem root_zero (n : ℕ) : root n 0 = 0 :=
  Real.zero_rpow (by positivity)

theorem normalized (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (h : FlatScale n s) :
    Tendsto (fun c => loss n s c / root n (gap n s c)) (𝓝[>] 0) (𝓝 (1/root n (coeff n s))) ∧
    Tendsto (fun c => dist n s c / root n (gap n s c)) (𝓝[>] 0) (𝓝 (constant n s)) := by
  have hp := root_pos n (coeff_pos hn hs)
  have he : Tendsto (fun c => root n (gap n s c) / c) (𝓝[>] 0) (𝓝 (root n (coeff n s))) := by
    apply (((root_cont n).tendsto _).comp h.2.1).congr'
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : 0 < c := hc
    simp only [Function.comp_apply,root]
    rw [Real.div_rpow (gap_pos hn hs hc').le (pow_nonneg hc'.le _),one_div,← Nat.cast_succ,
      Real.pow_rpow_inv_natCast hc'.le (Nat.succ_ne_zero _)]
  constructor
  · apply (h.1.div he hp.ne').congr'
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact div_div_div_cancel_right₀ (show c ≠ 0 from (show 0 < c from hc).ne') _ _
  unfold constant
  rw [Real.rpow_neg (coeff_pos hn hs).le,← div_eq_mul_inv]
  apply (h.2.2.div he hp.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact div_div_div_cancel_right₀ (show c ≠ 0 from (show 0 < c from hc).ne') _ _

end Planar.V
