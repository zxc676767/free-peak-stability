import ZUMotion
import ZUTrace
import ZURate

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZU
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s u d₀ y z : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {f : Space (m+2) → ℝ}
  {d l a b : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

theorem moved_limit (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (x : Space (m+2)) (ha : ∀ j, 0<a j) (hb : ∀ j, a j<b j) :
    Tendsto (fun j => observed s (l j) (d j) (G j) x (a j) (b j)) atTop
      (𝓝 (QC.cost Y F 0 x)) := by
  have h := moving hk hz hf hr hd hd' hl hG ha hb
  refine (moved_motion h x).congr' ?_
  filter_upwards [hG] with j hj
  rw [observed,abs_of_pos (step_pos s (hl j) (hd j) (ha j) (hb j)),
    PC.sections (R j) (hl j) hj.2 (ha j),PC.sections (R j) (hl j) hj.2 ((ha j).trans (hb j))]
  rfl

theorem drift_ordered (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (ha : ∀ j, 0<a j) (hb : ∀ j, a j<b j)
    (h₀ : (∫ ω, OP.power Y ω * F ω ∂σ (m+2))=0) :
    Tendsto (fun j => drift s (l j) (d j) (G j) (a j) (b j)) atTop (𝓝 0) := by
  have h := moving hk hz hf hr hd hd' hl hG ha hb
  refine (signed_motion h h₀).congr' ?_
  filter_upwards [hG] with j hj
  rw [drift,PC.sections (R j) (hl j) hj.2 (ha j),
    PC.sections (R j) (hl j) hj.2 ((ha j).trans (hb j))]
  rfl

theorem drift_limit (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hy : 0<y) (hz' : 0<z) (h₀ : (∫ ω, OP.power Y ω * F ω ∂σ (m+2))=0) :
    Tendsto (fun j => drift s (l j) (d j) (G j) y z) atTop (𝓝 0) := by
  rcases lt_trichotomy y z with h|rfl|h
  · exact drift_ordered hk hz hf hr hd hd' hl hG (a:=fun _ => y) (b:=fun _ => z)
      (fun _ => hy) (fun _ => h) h₀
  · simp [drift_same]
  simp_rw [drift_symm _ _ _ _ y z]
  exact drift_ordered hk hz hf hr hd hd' hl hG (a:=fun _ => z) (b:=fun _ => y)
    (fun _ => hz') (fun _ => h) h₀

theorem observed_limit (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (x : Space (m+2)) (hy : 0<y) (hz' : 0<z) (hne : y≠z) :
    Tendsto (fun j => observed s (l j) (d j) (G j) x y z) atTop
      (𝓝 (QC.cost Y F 0 x)) := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact moved_limit hk hz hf hr hd hd' hl hG x (a:=fun _ => y) (b:=fun _ => z)
      (fun _ => hy) (fun _ => h)
  simp_rw [observed_symm _ _ _ _ _ y z]
  exact moved_limit hk hz hf hr hd hd' hl hG x (a:=fun _ => z) (b:=fun _ => y)
    (fun _ => hz') (fun _ => h)

end Planar.ZU
