import CenterRigidity
import NDHeight
import QYGap
import MellinCap

/-! The original density interface used throughout Section 8. The
range here is the universal range, not an assertion of divergence
for every particular density outside it. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Dimension
open Center Ref
variable {n : ℕ} {s α : ℝ} {f : Space n → ℝ}

theorem Density.remark83_full (h : Density s f) (hn : 0 < n) (hs : 0 < s)
    (ha : α < 1+s) :
    let P := sampling f
    let Y := information f
    let m := ∫ x,Y x ∂P
    let B := Real.exp (-α*mu n s) * ∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α)
    Integrable (fun x => Real.exp (α*(Y x-m))) P ∧
    (∫ x,Real.exp (α*(Y x-m)) ∂P) ≤ B ∧
    ((∫ x,Real.exp (α*(Y x-m)) ∂P) = B ↔ α = 0 ∨ m = mu n s) ∧
    (m = mu n s ↔ P.map Y = (cube n).map (W n s)) ∧
    (m = mu n s ↔ ∃! z, ND.LinearLevels s f z) ∧
    IsGreatest {v : ℝ | ∃ g : Space n → ℝ, Density s g ∧
      (∫ x, test g α x ∂sampling g) = v} B ∧
    (∀ a : ℝ, (∀ g : Space n → ℝ, Density s g → Integrable (test g a) (sampling g))
      ↔ a < 1+s) := by
  have hl := ND.of_density hs h
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs' : 0 < 1+(n:ℝ)*s := by positivity
  have ha' := lt_min ha (ha.trans_le (show 1+s ≤ 1+(n:ℝ)*s by nlinarith))
  exact ⟨(h.remark83 hn hs ha).1,(h.remark83 hn hs ha).2,hl.exp_eq_iff hn hs' ha',
    hl.mean_iff_map hn hs',hl.linear_iff hn hs',(sharp83 hn hs).2.2.2 ha,
    fun a => (sharp83 (α:=a) hn hs).2.2.1⟩

end Planar.Dimension
