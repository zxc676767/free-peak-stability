import MAExtract
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {T : Fields n} {C : ℕ → Set (Space n)} {A : ℕ → Space n → Op n}

def MatrixLimit (C : ℕ → Set (Space n)) (A : ℕ → Space n → Op n) (T : Fields n) :=
  ∀ Z : Fields n, Tendsto (fun j => ∫ x in C j, ⟪cols (A j x), Z x⟫)
    atTop (𝓝 (∫ x, ⟪T x,Z x⟫))

theorem MatrixLimit.pairing (h : MatrixLimit C A T) (W : Mat n)
    (hi : ∀ j, IntegrableOn (fun x => |⟪cols (A j x),W⟫|) (C j))
    (hz : Tendsto (fun j => ∫ x in C j, |⟪cols (A j x),W⟫|) atTop (𝓝 0)) :
    ∀ᵐ x, ⟪T x,W⟫ = 0 := by
  apply ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (f:=fun x => ⟪T x,W⟫)
  · intro S _ hS
    letI : IsFiniteMeasure (volume.restrict S) := ⟨by simpa⟩
    exact ((Lp.memLp T).restrict S |>.integrable (by norm_num)).inner_const W
  intro S hs hm
  let Z := indicatorConstLp 2 hs hm.ne W
  have he : ∀ᵐ x, Z x = S.indicator (fun _ => W) x := indicatorConstLp_coeFn
  have he' (f : Space n → Mat n) :
      (fun x => ⟪f x,Z x⟫) =ᵐ[volume] S.indicator (fun x => ⟪f x,W⟫) := by
    filter_upwards [he] with x hx
    rw [hx]
    by_cases ht : x∈S <;> simp [ht]
  rw [← integral_indicator hs,← integral_congr_ae (he' T)]
  apply tendsto_nhds_unique (h Z)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun j => ?_) hz
  dsimp only [Function.comp_apply]
  rw [integral_congr_ae (ae_restrict_of_ae (he' (fun x => cols (A j x)))),setIntegral_indicator hs]
  refine abs_integral_le_integral_abs.trans (setIntegral_mono_set (hi j) ?_ ?_)
  · exact Eventually.of_forall fun _ => abs_nonneg _
  · exact Eventually.of_forall fun _ hx => hx.1

theorem MatrixLimit.traceless (h : MatrixLimit C A T)
    (hi : ∀ j, IntegrableOn (fun x => |tr (A j x)|) (C j))
    (hz : Tendsto (fun j => ∫ x in C j, |tr (A j x)|) atTop (𝓝 0)) :
    ∀ᵐ x, ∑ i, ⟪(EuclideanSpace.basisFun (Fin n) ℝ) i,T x i⟫ = 0 := by
  let W := cols (ContinuousLinearMap.id ℝ (Space n))
  have he (L : Op n) : ⟪cols L,W⟫ = tr L := by
    rw [real_inner_comm,PiLp.inner_apply]
    rfl
  have hh := h.pairing W (by simp only [he]; exact hi) (by simp only [he]; exact hz)
  filter_upwards [hh] with x hx
  rw [real_inner_comm,PiLp.inner_apply] at hx
  exact hx

def unitCol (i : Fin n) (a : Space n) : Mat n :=
  (WithLp.equiv 2 (Fin n → Space n)).symm (fun k => if k = i then a else 0)

theorem col_test (M : Mat n) (i : Fin n) (a : Space n) :
    ⟪M,unitCol i a⟫ = ⟪M i,a⟫ := by
  rw [PiLp.inner_apply]
  change ∑ k, ⟪M k,if k = i then a else 0⟫ = _
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro k _ hk
    rw [if_neg hk,inner_zero_right]
  · simp

end Planar.LV
