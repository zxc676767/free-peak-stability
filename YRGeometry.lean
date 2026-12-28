import YRShift

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YR
open Dimension NP NJ OP OQ BL
open ND Ref OR OX
variable {m : ℕ} {s y t : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {d l k : ℕ → ℝ} {E β : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ} {Z : ℕ → Space (m+2)} {x : Space (m+2)}


/-- Uniform interior nondegeneracy at a fixed positive height is preserved
by the common translation and the vanishing scale perturbation. -/
theorem trial_geometry (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hr : Recovery Y 0 2 F E d R)
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hd' : Tendsto d atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (β : ℝ) (x : Space (m+2)) (hy : 0<y) :
    Near Y (fun j => trial s (l j) (d j) (G j) β x y) ∧
    Tendsto (fun j => volume.real (trial s (l j) (d j) (G j) β x y))
      atTop (𝓝 (volume.real Y)) ∧
    ∀ᶠ j in atTop, PR.Solid (trial s (l j) (d j) (G j) β x y) ∧
      0∈interior (trial s (l j) (d j) (G j) β x y) := by
  let S := fun j => ZU.slice (R j) s (l j) y
  have hA (j) := (R j).G.H.left
  have hB (j) := (R j).G.H.right
  have hv (j) := Ioo_subset_Icc_self (PC.phase_in s (hl j) hy)
  have hS (j) : PR.Solid (S j) := OQ.stable (hA j) (hB j) (hv j)
  have hN : Near Y S := hr.nearA.interval hr.nearB hk hA hB hv
  let a := fun j => max (1/2) (ratio s (l j) (d j) β y)
  let z := fun j => movement s (l j) (d j) β x y
  have hp := T_pos s hy
  have hden := denom_limit s β y hl' hd'
  have ha (j) : 0<a j := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have he : Tendsto (fun j => ratio s (l j) (d j) β y) atTop (𝓝 1) := by
    simpa only [div_self hp.ne'] using (ZU.rad_limit s y hl').div hden hp.ne'
  have ht : Tendsto a atTop (𝓝 1) := by
    simpa only [max_eq_right (by norm_num : (1:ℝ)/2≤1)] using
      (tendsto_const_nhds (x:=(1:ℝ)/2)).max he
  have hz' : Tendsto z atTop (𝓝 0) := by
    simpa only [zero_mul,neg_zero,zero_div,zero_smul] using
      (((hl'.mul hd').neg.div hden hp.ne').smul (tendsto_const_nhds (x:=x)))
  let V := fun j => shell (S j) (z j) (a j)
  have hV (j) : PR.Solid (V j) := QB.shell_body (hS j) (ha j) (z j)
  have hT : Near Y V := QB.shell_near hk hN hS ha ht hz'
  have hE : ∀ᶠ j in atTop, V j=trial s (l j) (d j) (G j) β x y := by
    filter_upwards [hG,he.eventually_const_lt (by norm_num : (1:ℝ)/2<1)] with j hj hy'
    dsimp only [V,a]
    rw [max_eq_right hy'.le,shell_identity s _ _ β x (hl j) hy,PC.sections (R j) (hl j) hj.2 hy]
    rfl
  obtain ⟨_,_,hi⟩ := PC.inner hk hz hV hT
  refine ⟨?_,(hT.mass hk hV).congr' (hE.mono fun _ hj => congrArg volume.real hj),?_⟩
  · unfold Near at *
    exact hT.congr' (hE.mono fun _ hj => congrArg (hausdorffDist Y) hj)
  filter_upwards [hE,hi] with j hj hj'
  rw [←hj]
  exact ⟨hV j,hj'.1⟩

end Planar.YR
