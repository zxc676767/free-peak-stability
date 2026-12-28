import YLShape
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YL
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s y t C : ℝ} {Y : Set (Space (m+2))}
  {G g : ℕ → Space (m+2) → ℝ} {d l : ℕ → ℝ} {E : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


theorem point (hk : PR.Solid Y) (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hg : ∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s)
    (hy : 0<y)
    (hB : ∀ j, XU.density (G j) (g j) (l j*d j) y ≤ C)
    (hS : ∀ j, PR.Solid (ZU.slice (R j) s (l j) y))
    (hn : Near Y (fun j => ZU.slice (R j) s (l j) y)) :
    Tendsto (fun j => volume.real (ZZ.adjusted s (l j) (G j) (g j) y)) atTop (𝓝 (volume.real Y)) ∧
    ∃ B : ℝ, 0≤B ∧ ∀ᶠ j in atTop,
      delta (ZU.slice (R j) s (l j) y) (ZZ.adjusted s (l j) (G j) (g j) y) ≤ B*(l j*d j) := by
  let B := |C| / XT.w (m+2) s y
  have hw := XT.w_pos (m+2) s hy
  have hb : ∀ᶠ j in atTop,
      delta (ZU.slice (R j) s (l j) y) (ZZ.adjusted s (l j) (G j) (g j) y) ≤ B*(l j*d j) := by
    filter_upwards [hG,hg] with j hj hq
    have h := ZZ.one_price hj.1 hq.1 (hd j) (hl j) hy
    rw [PC.sections (R j) (hl j) hj.2 hy] at h
    exact (div_le_iff₀ (mul_pos (hl j) (hd j))).mp
      (h.trans (div_le_div_of_nonneg_right ((hB j).trans (le_abs_self C)) hw.le))
  refine ⟨?_,B,div_nonneg (abs_nonneg _) hw.le,hb⟩
  have hu : Tendsto (fun j => B*(l j*d j)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using (hl'.mul hd').const_mul B
  have ht : Tendsto (fun j => volume.real (ZZ.adjusted s (l j) (G j) (g j) y)-
      volume.real (ZU.slice (R j) s (l j) y)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
    filter_upwards [hG,hg,hb] with j hj hq hw'
    have hc : IsCompact (ZZ.adjusted s (l j) (G j) (g j) y) :=
      (hq.1.compact_ge (mul_pos hj.1.M_eq.1 (Real.exp_pos _))).smul _
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact (QD.volume_delta (hS j).compact hc).trans hw'
  simpa only [sub_add_cancel,zero_add] using ht.add (hn.mass hk hS)

end Planar.YL
