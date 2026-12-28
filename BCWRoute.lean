import BCHScale
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCW
open Dimension ND Ref HG BAP BBF NP
variable {n : ℕ} {s c d y t a z β r u C : ℝ} {K P W A : Set (Space (n+1))}
    {F G : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {l : Dual (n+1)} {b D R : ℕ → ℝ} {Z : ℕ → Space (n+1)}


theorem route {f : ℝ → ℝ} (hf : HasDerivAt f a 0)
    (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 β)) :
    Tendsto (fun j => (f (D j*b j)-f 0)/D j) atTop (𝓝 (a*β)) := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf
  simp only [zero_add,smul_eq_mul,inv_mul_eq_div] at hf
  let g := fun v : ℝ => if v=0 then a else (f v-f 0)/v
  have hg : Tendsto g (𝓝 0) (𝓝 a) := by
    intro S hS
    have hh : ∀ᶠ v in 𝓝[≠] (0:ℝ), (f v-f 0)/v ∈ S := hf hS
    change ∀ᶠ v in 𝓝 (0:ℝ), g v ∈ S
    filter_upwards [eventually_nhdsWithin_iff.mp hh] with v hv
    by_cases hv' : v=0
    · simpa only [g,if_pos hv'] using mem_of_mem_nhds hS
    simpa only [g,if_neg hv'] using hv hv'
  have ht := hD.mul hb
  rw [zero_mul] at ht
  refine ((hg.comp ht).mul hb).congr' (Eventually.of_forall fun j => ?_)
  change g (D j*b j)*b j = _
  by_cases hj : b j=0
  · simp [hj]
  rw [show g (D j*b j) = _ from if_neg (mul_ne_zero (hd j).ne' hj)]
  have hd' := hd j
  field_simp
  ring

end Planar.BCW
