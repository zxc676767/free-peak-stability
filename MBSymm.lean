import MBPair
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {T : Fields n} {C : ℕ → Set (Space n)} {A : ℕ → Space n → Op n}

def deviator (M : Mat n) :=
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  (∑ i, ⟪b i,M i⟫) = 0 ∧ (∀ i j, ⟪M i,b j⟫ = ⟪b i,M j⟫)

theorem MatrixLimit.symmetric (h : MatrixLimit C A T)
    (hs : ∀ j, ∀ᵐ x, ∀ a b, ⟪A j x a,b⟫ = ⟪a,A j x b⟫) :
    ∀ᵐ x, ∀ i k, ⟪T x i,(EuclideanSpace.basisFun (Fin n) ℝ) k⟫ =
      ⟪(EuclideanSpace.basisFun (Fin n) ℝ) i,T x k⟫ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ?_
  let W := unitCol i (b k) - unitCol k (b i)
  have he (M : Mat n) : ⟪M,W⟫ = ⟪M i,b k⟫ - ⟪b i,M k⟫ := by
    unfold W
    rw [inner_sub_right,col_test,col_test,real_inner_comm (M k)]
  have hz (j) : (fun x => |⟪cols (A j x),W⟫|) =ᵐ[volume.restrict (C j)] fun _ => (0:ℝ) := by
    filter_upwards [ae_restrict_of_ae (hs j)] with x hx
    rw [he]
    change |⟪A j x (b i),b k⟫-⟪b i,A j x (b k)⟫|=0
    rw [hx,sub_self,abs_zero]
  have hi (j) := (integrable_zero _ _ _).congr (hz j).symm
  have hh := h.pairing W hi (by simp_rw [integral_congr_ae (hz _),integral_zero];exact tendsto_const_nhds)
  filter_upwards [hh] with x hx
  rw [he] at hx
  exact sub_eq_zero.mp hx

theorem MatrixLimit.transport {B : ℕ → Set (Space n)}
    {X Y : ℕ → Space n → Space n} (w : ℕ → Space n) {δ : ℕ → ℝ} {D : ℝ}
    (h : ∀ j, Transport (B j) (C j) (X j) (Y j))
    (hδ : ∀ j, 0 < δ j) (ht : Tendsto δ atTop (𝓝 0))
    (he : ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2)
    (hw : MatrixLimit C (fun j => fderiv ℝ (scaled (X j) (w j) (δ j))) T) :
    ∀ᵐ x, deviator (T x) := by
  have hh := hw.traceless (fun j => ((h j).divergence (w j) (hδ j) (he j)).1)
    (divergence_tends w h hδ ht he)
  exact hh.and (hw.symmetric fun j => (h j).symmetric _ _)

end Planar.LV
