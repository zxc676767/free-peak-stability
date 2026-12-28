import MBSymm
import MCResult
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


variable {v : Velocity n} {T : Fields n} {K : Set (Space n)} {φ : Space n → ℝ}

private theorem prod_int (T : Fields n) (i : Fin n) (a : Space n)
    (hc : Continuous φ) (hk : HasCompactSupport φ) :
    Integrable (fun x => ⟪T x i,a⟫*φ x) := by
  let f := fun x => φ x • probe i a
  have hm : MemLp f 2 (volume : Measure (Space n)) :=
    (hc.smul continuous_const).memLp_of_hasCompactSupport
      (hk.smul_right (f':=fun _ => probe i a))
  refine (L2.integrable_inner (𝕜:=ℝ) T (hm.toLp _)).congr ?_
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx]
  dsimp only [f]
  rw [real_inner_smul_right,probe_apply,mul_comm]

private theorem support_dir (φ : Space n → ℝ) (u : Space n) :
    tsupport (fun x => fderiv ℝ φ x u) ⊆ tsupport φ := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  refine tsupport_fderiv_subset ℝ (subset_tsupport _ ?_)
  intro hz
  apply hx
  change fderiv ℝ φ x u = 0
  rw [hz,ContinuousLinearMap.zero_apply]

private theorem second_dir (hφ : ContDiff ℝ 2 φ) (x u w : Space n) :
    fderiv ℝ (fun y => fderiv ℝ φ y u) x w = fderiv ℝ (fderiv ℝ φ) x w u := by
  have hd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hh := (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x
    (hd.differentiable le_rfl x).hasFDerivAt
  exact congrArg (fun L : Space n →L[ℝ] ℝ => L w) hh.fderiv

/-- A velocity whose weak Jacobian is symmetric and traceless is
distributionally harmonic in every component of the interior. -/
theorem weak_harmonic (h : ∀ᵐ x, deviator (T x))
    (hd : ∀ (ψ : Space n → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ interior K → ∀ (i : Fin n) (a : Space n),
        (∫ x, ⟪T x i,a⟫*ψ x) =
          -(∫ x, ⟪v x,a⟫*fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin n) ℝ i)))
    (hφ : ContDiff ℝ 2 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ interior K)
    (k : Fin n) :
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    (∑ i, ∫ x, ⟪v x,e k⟫ * fderiv ℝ (fderiv ℝ φ) x (e i) (e i)) = 0 := by
  intro e
  let D := fun (j : Fin n) (x : Space n) => fderiv ℝ φ x (e j)
  have hc (j) : ContDiff ℝ 1 (D j) :=
    (hφ.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiff_const
  have hb (j) := hk.fderiv_apply ℝ (e j)
  have hx (i j l : Fin n) :
      (∫ x, ⟪v x,e l⟫ * fderiv ℝ (fderiv ℝ φ) x (e i) (e j)) =
        -(∫ x, ⟪T x i,e l⟫ * D j x) := by
    rw [hd _ (hc j) (hb j) ((support_dir φ (e j)).trans hs) i (e l),neg_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => congrArg (fun r => ⟪v x,e l⟫*r)
      (second_dir hφ x (e j) (e i)).symm
  have he (i : Fin n) :
      (∫ x, ⟪v x,e k⟫ * fderiv ℝ (fderiv ℝ φ) x (e i) (e i)) =
        -(∫ x, ⟪T x i,e i⟫ * D k x) := by
    rw [hx i i k,← hx i k i]
    have hy : (∫ x, ⟪T x i,e k⟫*D i x) = (∫ x, ⟪T x k,e i⟫*D i x) := by
      apply integral_congr_ae
      filter_upwards [h] with x hx
      exact congrArg (fun r => r*D i x) ((hx.2 i k).trans (real_inner_comm _ _))
    rw [hy,← hx k i i]
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg (fun r => ⟪v x,e i⟫*r)
      (hφ.contDiffAt.isSymmSndFDerivAt (by simp) (e k) (e i))
  rw [Finset.sum_congr rfl (fun i _ => he i),Finset.sum_neg_distrib,
    ← integral_finset_sum _ (fun i _ => prod_int T i (e i) (hc k).continuous (hb k))]
  have hz : (fun x => ∑ i, ⟪T x i,e i⟫ * D k x) =ᵐ[volume] fun _ => (0:ℝ) := by
    filter_upwards [h] with x hx
    rw [← Finset.sum_mul,show ∑ i, ⟪T x i,e i⟫ = 0 by
      exact (Finset.sum_congr rfl (fun i _ => real_inner_comm _ _)).trans hx.1,zero_mul]
  rw [integral_congr_ae hz,integral_zero,neg_zero]

end Planar.LV

