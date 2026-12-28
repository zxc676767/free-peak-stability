import MCWeak

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


variable {F : ℕ → Space n → Space n} {U : ℕ → Set (Space n)}
  {v : Velocity n} {T : Fields n} {φ : Space n → ℝ}

theorem weak_derivative (hF : ∀ j, ∃ L : ℝ≥0, LipschitzWith L (F j))
    (hv : ∀ z : Velocity n, Tendsto (fun j => ∫ x in U j, ⟪F j x,z x⟫)
      atTop (𝓝 (∫ x, ⟪v x,z x⟫)))
    (hT : ∀ Z : Fields n, Tendsto (fun j =>
      ∫ x in U j, ⟪cols (fderiv ℝ (F j) x),Z x⟫)
      atTop (𝓝 (∫ x, ⟪T x,Z x⟫)))
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (hs : ∀ᶠ j in atTop, tsupport φ ⊆ U j)
    (i : Fin n) (a : Space n) :
    (∫ x, ⟪T x i,a⟫*φ x) =
      -(∫ x, ⟪v x,a⟫*fderiv ℝ φ x (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ i
  have h₀ : ∀ᶠ j in atTop, ∀ x∉U j, φ x=0 := by
    filter_upwards [hs] with j hj
    intro x hx
    exact by_contra fun h => hx (hj (subset_tsupport _ h))
  have h₁ : ∀ᶠ j in atTop, ∀ x∉U j, fderiv ℝ φ x e=0 := by
    filter_upwards [hs] with j hj
    intro x hx
    have hu : fderiv ℝ φ x = 0 := by
      by_contra h
      exact hx (hj (tsupport_fderiv_subset ℝ (subset_tsupport _ h)))
    rw [hu,ContinuousLinearMap.zero_apply]
  have h₂ := weak_pair (U:=U) (G:=fun j x => cols (fderiv ℝ (F j) x)) (u:=T)
    hT hφ.continuous hk h₀ (probe i a)
  simp only [probe_apply] at h₂
  have h₃ := weak_pair (U:=U) (G:=F) (u:=v) hv
    ((hφ.continuous_fderiv le_rfl).clm_apply continuous_const) (hk.fderiv_apply ℝ e) h₁ a
  refine tendsto_nhds_unique h₂ (h₃.neg.congr' (Eventually.of_forall fun j => ?_))
  obtain ⟨L,hL⟩ := hF j
  exact (integration_parts hL hφ hk e a).symm

end Planar.LV

