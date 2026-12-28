import IDEOpt
import BATLower
import BAVRecovery
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BAT
open Dimension ND Ref HG BAP YH XT
variable {n : ℕ} {s c d y t a z : ℝ} {K P W A : Set (Space (n+1))}
    {F : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {f g : Space (n+1) → ℝ}

variable {C : ℝ} {D : ℕ → ℝ} {r : ℕ → ℝ → ℝ}
  {Z : ℕ → Space (n+1)} {L : ℕ → Set (Space (n+1))}
  {G H : ℕ → Space (n+1) → ℝ}

open BAV
variable {ε η : ℝ} {f₀ : ℝ → Space (n+1) → ℝ}

set_option maxHeartbeats 600000 in
/-- Positive extra contact price for every comparison in a given drift class.
The patch size is chosen from the limiting cut, independently of the comparison. -/
theorem cut_price (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1)
    (hf : Realizes s (BAV.cut (n+1) ε) (BAV.cut (n+1) η) (mark (n+1) ε) f₀) :
    ∃ q>0, ∀ (C : ℝ) (D : ℕ → ℝ) (r : ℕ → ℝ → ℝ) (Z : ℕ → Space (n+1))
      (x : Space (n+1)) (L : ℕ → Set (Space (n+1))) (H : ℕ → Space (n+1) → ℝ),
      BAV.width (n+1) η < total (n+1) x →
      (∀ j, 0<D j) → Tendsto D atTop (𝓝 0) → Tendsto Z atTop (𝓝 x) →
      (∀ y>0, Tendsto (fun j => r j y) atTop (𝓝 (T s y))) →
      (∀ᶠ j in atTop, IsCompact (L j) ∧ Convex ℝ (L j) ∧ 0∈L j) →
      (∀ᶠ j in atTop, Law s (H j)) →
      (∀ y>0, ∀ᶠ j in atTop,
        HI.slice (H j) (M (f₀ (D j))) y = BL.shell (L j) (D j • Z j) (r j y)) →
      (∀ᶠ j in atTop, 2*BL.tv (f₀ (D j)) (H j)/(M (f₀ (D j))*D j)≤C) →
      let R := q*(total (n+1) x-BAV.width (n+1) η)
      R*YH.price (n+1) s c < R*ICZ.priceStar (n+1) s c ∧
      R*ICZ.priceStar (n+1) s c ≤ C := by
  obtain ⟨e,z,a,hz,ha,he,hj,hg⟩ := patch hn hε
  let F := closedBall (0:Space n) a
  have hv : 0<volume.real F := ENNReal.toReal_pos
    (measure_closedBall_pos volume (0:Space n) ha).ne' measure_closedBall_lt_top.ne
  have hq := mul_pos (div_pos hv hz) (FG.J_pos hs)
  refine ⟨_,hq,?_⟩
  intro C D r Z x L H hx hd hD hZ hr hw hH hFit hC R

  let K := NJ.center (BAV.cut (n+1) ε) (mark (n+1) ε)
  have hk := (OP.center_body (cut_solid hn hε) (mark (n+1) ε)).compact
  have hk' : ∀ y∈K, (e y).1≤0 := by
    intro y hy
    have hi : |total (n+1) (mark (n+1) ε+y)|≤BAV.width (n+1) ε := hy.2
    rw [map_add,mark_total hn] at hi
    rw [he]
    linarith only [(abs_le.mp hi).2]
  have hp' : ∀ y∈BAV.cut (n+1) η, (e y).1≤(e (mark (n+1) η)).1 := by
    intro y hy
    rw [he,he,mark_total hn]
    exact (abs_le.mp hy.2).2
  have hi := window_lower (G:=f₀ ∘ D) (H:=H) hn hs hc hj hz
    (isCompact_closedBall (0:Space n) a) (convex_closedBall _ _) (mem_closedBall_self ha.le)
    ha hk hk' hg (cut_compact _ _) (mark_mem hn hη) hp' hd hD hZ hr hw
    (Eventually.of_forall fun j => ⟨(hf _ (hd j)).1,fun y hy => (hf _ (hd j)).2.1 y hy.le⟩)
    hH hFit hC
  refine ⟨mul_lt_mul_of_pos_left (IDE.premium hn hs hc) (mul_pos hq (sub_pos.mpr hx)),?_⟩
  rw [signedArea,he,he,mark_total hn] at hi
  unfold R F
  linarith only [hi]

end Planar.BAT
