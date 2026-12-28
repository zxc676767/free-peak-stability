import NCRemainder
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NC
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

variable {F : ℕ → Space n → ℝ} {ε : ℕ → ℝ}

theorem bridge_criterion (hn : 2≤n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : ∀ j, Law s (F j)) (hε : ∀ j, 0<ε j) (ht : Tendsto ε atTop (𝓝 0))
    (hb : ∀ j, V.errorV s (F j) ≤ ε j)
    (h₁ : Tendsto (fun j => V.errorV s (F j)/ε j) atTop (𝓝 1)) :
    let c := ceiling n s u v
    let G := fun j => recon s u v (F j)
    Tendsto (fun j => FP.dist s (F j)/Real.sqrt (ε j)) atTop (𝓝 c) ↔
      Tendsto (fun j => slack s u v (F j)/ε j) atTop (𝓝 0) ∧
      Tendsto (fun j => FP.dist s (G j)/Real.sqrt (V.errorV s (G j))) atTop (𝓝 c) := by
  let c := ceiling n s u v
  let G := fun j => recon s u v (F j)
  let T := fun j => widened s u v (ε j) (F j)
  have hn' : 0<n := by omega
  have hF := near_sequence hn hs hf hε ht hb h₁
  obtain ⟨C,hC,hL⟩ := NL.near_bound hn' hs h
  have hΔ : Tendsto (fun j => FP.dist s (F j)/Real.sqrt (ε j) -
      FP.dist s (G j)/Real.sqrt (ε j)) atTop (𝓝 0) := by
    refine scale_difference (F:=fun j => FP.dist s (F j)) (G:=fun j => FP.dist s (G j))
      (Eventually.of_forall hε) ht ⟨C,hC,?_⟩
    filter_upwards [hF.eventually hL] with j hj
    exact hj.2.2.2.trans (mul_le_mul_of_nonneg_left (hb j) hC.le)

  obtain ⟨hT,hr,hsat⟩ := budget_ratios hn hs h hf hε ht hb h₁
  have hp (j) : 0<T j := (widen s u v (hε j) (hb j)).1
  have hm (j) : V.errorV s (G j) ≤ T j := (widen s u v (hε j) (hb j)).2
  have hg (j) : Law s (G j) := (reconstruct hn' hs (hf j) h.lo h.hi).1
  exact (scale_iff (F:=fun j => FP.dist s (F j)/Real.sqrt (ε j))
    (G:=fun j => FP.dist s (G j)/Real.sqrt (ε j)) hΔ).trans
      ((rescale (D:=fun j => FP.dist s (G j)) hε hp hr).trans
        ((sequence_budget hn hs h hg hp hT hm).trans (hsat.and Iff.rfl)))

theorem equality (hn : 2≤n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : ∀ j, Law s (F j)) (hε : ∀ j, 0<ε j) (ht : Tendsto ε atTop (𝓝 0))
    (hb : ∀ j, V.errorV s (F j) ≤ ε j) :
    let c := ceiling n s u v
    let A := fun j => level (F j) u
    let B := fun j => level (F j) v
    Tendsto (fun j => FP.dist s (F j)/Real.sqrt (ε j)) atTop (𝓝 c) ↔
      Tendsto (fun j => V.errorV s (F j)/ε j) atTop (𝓝 1) ∧
      Tendsto (fun j => slack s u v (F j)/ε j) atTop (𝓝 0) ∧
      Tendsto (fun j => NL.objective s u v (A j) (B j) /
        Real.sqrt (NL.energy s u v (A j) (B j))) atTop (𝓝 c) := by
  dsimp only
  have he (j : ℕ) : NL.objective s u v (level (F j) u) (level (F j) v) =
      FP.dist s (recon s u v (F j)) :=
    ((actual (hf j) h.lo h.hi).geom_dist (by omega) hs h.lo h.hi).symm
  have hd (j : ℕ) : NL.energy s u v (level (F j) u) (level (F j) v) =
      V.errorV s (recon s u v (F j)) :=
    ((actual (hf j) h.lo h.hi).energy_eq (by omega) hs h.lo h.hi).symm
  simp only [he,hd]
  constructor
  · intro ha
    have h₁ := ((sequence_budget hn hs h hf hε ht hb).mp ha).1
    exact ⟨h₁,(bridge_criterion hn hs h hf hε ht hb h₁).mp ha⟩
  rintro ⟨h₁,h₂⟩
  exact (bridge_criterion hn hs h hf hε ht hb h₁).mpr h₂
end Planar.NC
