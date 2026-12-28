import PCConclusion
import PCAffine
import LUResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension NI ND NP NJ OQ ON Ref OR OX
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {s E u v τ η : ℝ} {g : Dir (m+2) → ℝ} {δ : ℕ → ℝ}
  {R : ℕ → Trial m} {F : Space (m+2) → ℝ}




/-- The null space of the relaxed quadratic energy on aligned traces
consists exactly of the infinitesimal translations and dilations. -/
theorem energy_iff (h : OP.Aligned K S T H δ g) :
    0<relaxed K g ↔ Nonaffine K g := by
  refine ⟨positive_nonaffine h.body h.center (attain h).2.1,?_⟩
  intro hi
  have hn : 0<m+2 := by omega
  have hs : 0<1+((m+2:ℕ):ℝ)*(0:ℝ) := by simp
  obtain ⟨R,l,G,hR,hl,_,hG,_,hv,⟨c,hc,_,_,hh⟩,_⟩ := joint_distance h hi
    OQ.shrink_in OQ.shrink_lim hs (L:=fun _ => 1) (fun _ => zero_lt_one)
  obtain ⟨C,hC,hU⟩ := JS.global_dist hn hs (LU.quantitative hn)
  have hb : (c/C)^2≤relaxed K g := by
    apply ge_of_tendsto hv
    filter_upwards [hG,hh] with j hf hj
    have ha := mul_pos (hl j).1 (OQ.shrink_in j).1
    rw [le_div_iff₀ (sq_pos_of_pos ha),←mul_pow]
    apply Real.le_sqrt (by positivity) (sub_nonneg.mpr (hf.1.var_sharp hn hs).1) |>.mp
    rw [div_mul_eq_mul_div,div_le_iff₀' hC]
    exact hj.1.trans (hU _ hf.1)
  exact (sq_pos_of_pos (div_pos hc hC)).trans_le hb

theorem energy_zero_iff (h : OP.Aligned K S T H δ g) :
    relaxed K g=0 ↔ ∃ (b : ℝ) (x : Space (m+2)), ∀ᵐ ω ∂σ (m+2), g ω=b+nu K 0 ω x := by
  have hh := not_congr (energy_iff h)
  have he : relaxed K g≤0 ↔ relaxed K g=0 := ⟨fun h₀ => le_antisymm h₀ (attain h).1,
    fun h₀ => h₀.le⟩
  rw [not_lt,he] at hh
  simpa only [Nonaffine,not_not] using hh

end Planar.PC