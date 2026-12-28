import HBBase
import FPBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HG
open Dimension ND BP BL Ref HB
variable {n m : ℕ} {s c t u v a b d y y' : ℝ} {U V W : Set (Space n)} {z : Space n}

def delta (U V : Set (Space n)) := volume.real (U \ V) + volume.real (V \ U)
def coeff (m : ℕ) (s : ℝ) :=
  ((T s 1)^(m+2) * (T s 3 - T s 2)) / (2 * (T s 4 + 1)^2)

theorem coeff_pos (m : ℕ) (s : ℝ) : 0 < coeff m s := by
  unfold coeff
  have h₁ := T_pos s (by norm_num : (0:ℝ) < 1)
  have h₂ := T_pos s (by norm_num : (0:ℝ) < 4)
  have h₃ := sub_pos.mpr (T_strict s (by norm_num : (2:ℝ) < 3))
  positivity

theorem delta_nn (U V : Set (Space n)) : 0 ≤ delta U V :=
  add_nonneg measureReal_nonneg measureReal_nonneg

theorem delta_symm (U V : Set (Space n)) : delta U V = delta V U := by
  unfold delta
  exact add_comm _ _

theorem delta_empty (U : Set (Space n)) : delta U ∅ = volume.real U := by
  simp [delta]

theorem delta_triangle (hU : IsCompact U) (hV : IsCompact V) (hW : IsCompact W) :
    delta U W ≤ delta U V + delta V W := by
  have aux {A B C : Set (Space n)} (hA : IsCompact A) (hB : IsCompact B) :
      volume.real (A \ C) ≤ volume.real (A \ B) + volume.real (B \ C) := by
    have hs : (A \ B) ∪ (B \ C) ⊆ A ∪ B := union_subset_union diff_subset diff_subset
    have hm : volume ((A \ B) ∪ (B \ C)) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono hs) (hA.union hB).measure_lt_top)
    refine le_trans (measureReal_mono ?_ hm) (measureReal_union_le _ _)
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inr ⟨h,hx.2⟩
    exact Or.inl ⟨hx.1,h⟩
  rw [delta,delta,delta,add_add_add_comm,add_comm (volume.real (V \ U))]
  exact add_le_add (aux hU hV) (aux hW hV)

end Planar.HG
