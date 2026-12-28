import TSTail
import TCPos

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TS
open BP Dimension ND MT
variable {n : ℕ} {s a m x y z C : ℝ} {f : Space n → ℝ}


open TA
variable {u : ℕ → ℝ} {φ : ℕ → ℕ}

def scaled (n : ℕ) (s : ℝ) := tau n s * best n s

theorem near (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hd : |shift n s| < 1) (hc : 0 < C) (h : C < scaled n s) :
    ∃ z ∈ interval s, |std n s z| ≤ 1/C+1 ∧
      C * (cost n s z / tau n s) < head n s z * (1-head n s z) := by
  have hp := tau_pos hn hs
  obtain ⟨a,ha,he⟩ := (maximum hn hs).1
  have hl : C/tau n s < TF.quotient (interval s) n (weight s) (time s) a := by
    rw [ratio_eq hn hs ha,he,div_lt_iff₀ hp,mul_comm]
    exact h
  obtain ⟨z,hz,hr,hc'⟩ := (model hn hs).select_near ha hl
  refine ⟨z,hz,?_,?_⟩
  · have heq : std n s z = (time s z-mean0 n s)/tau n s+shift n s := by
      unfold std shift mean0;ring
    rw [heq]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ hd.le
    rw [abs_div,abs_of_pos hp,le_div_iff₀ hc]
    convert hc'.le using 1
    unfold mean0;ring
  rw [TF.cutRatio,lt_div_iff₀ ((model hn hs).cost_pos hz)] at hr
  rw [div_mul_eq_mul_div,mul_div_assoc] at hr
  exact hr

end Planar.TS
