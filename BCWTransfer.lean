import BCWTip
import BCWRoute
import BCWError
import BCHPatch
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCW
open Dimension ND Ref HG BAP BBF NP
variable {n : ℕ} {s c d y t a z β r u C : ℝ} {K P W A : Set (Space (n+1))}
    {F G : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {l : Dual (n+1)} {b D R : ℕ → ℝ} {Z : ℕ → Space (n+1)}


open BCH
theorem transfer (hn : 1<n+1) (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0))
    (hC : 0<C) (ha : IsCompact A) (hw : IsCompact W)
    {U : ℕ → Set (Space (n+1))} (he : A∩K=below e A 0)
    (hh : ∀ᶠ j in atTop, ∀ v∈A, v∉(C*D j) • W → (v∈U j ↔ (e v).1≤D j*b j))
    (hf : HasDerivAt (mass e A) a 0) (hb : Tendsto b atTop (𝓝 β)) :
    Tendsto (fun j => (volume.real (A∩U j)-volume.real (A∩K))/D j) atTop (𝓝 (a*β)) := by
  have ht : Tendsto (fun j => (volume.real (A∩U j)-mass e A (D j*b j))/D j) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (vanishes hn hd hD hC W)
    filter_upwards [hh] with j hj
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (hd j)]
    exact div_le_div_of_nonneg_right (mass_diff (V:={v | (e v).1≤D j*b j}) ha (hw.smul _) hj) (hd j).le
  have hl := ht.add (route hf hd hD hb)
  rw [zero_add] at hl
  refine hl.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [←add_div,sub_add_sub_cancel,he]
  rfl

end Planar.BCW
