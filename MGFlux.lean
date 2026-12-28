import MEHarmonic
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


variable {v : Velocity n} {T : Fields n} {K : Set (Space n)} {φ : Space n → ℝ}

private theorem trace_test (T : Fields n) (i : Fin n) (a : Space n)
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

theorem interior_flux (h : ∀ᵐ x, deviator (T x))
    (hd : ∀ (ψ : Space n → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ interior K → ∀ (i : Fin n) (a : Space n),
        (∫ x, ⟪T x i,a⟫*ψ x) =
          -(∫ x, ⟪v x,a⟫*fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin n) ℝ i)))
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ interior K) :
    (∫ x in K, fderiv ℝ φ x (v x)) = 0 := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let g (i : Fin n) (x : Space n) := ⟪v x,e i⟫ * fderiv ℝ φ x (e i)
  have hi (i : Fin n) : Integrable (g i) := by
    let f := fun x => (fderiv ℝ φ x (e i)) • e i
    have hm : MemLp f 2 (volume : Measure (Space n)) :=
      (((hφ.continuous_fderiv le_rfl).clm_apply continuous_const).smul continuous_const).memLp_of_hasCompactSupport
        ((hk.fderiv_apply ℝ (e i)).smul_right (f':=fun _ => e i))
    refine (L2.integrable_inner (𝕜:=ℝ) v (hm.toLp _)).congr ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
    dsimp only [f,g]
    rw [real_inner_smul_right,mul_comm]
  have he (x : Space n) : fderiv ℝ φ x (v x) = ∑ i, g i x := by
    have hh := congrArg (fderiv ℝ φ x) (e.sum_repr' (v x)).symm
    rw [map_sum] at hh
    refine hh.trans (Finset.sum_congr rfl ?_)
    intro i _
    rw [map_smul,smul_eq_mul,real_inner_comm]
  have hout (x) (hx : x ∉ K) : fderiv ℝ φ x (v x) = 0 := by
    have hz : fderiv ℝ φ x = 0 := by
      by_contra hn
      exact hx (interior_subset (hs (tsupport_fderiv_subset ℝ (subset_tsupport _ hn))))
    rw [hz,ContinuousLinearMap.zero_apply]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  · simp_rw [he]
    rw [integral_finset_sum _ (fun i _ => hi i)]
    have hu (i) : (∫ x, g i x) = -(∫ x, ⟪T x i,e i⟫*φ x) := by rw [hd _ hφ hk hs,neg_neg]
    simp_rw [hu,Finset.sum_neg_distrib]
    rw [← integral_finset_sum _ (fun i _ => trace_test T i (e i) hφ.continuous hk)]
    suffices (∫ x, ∑ i, ⟪T x i,e i⟫*φ x) = 0 by rw [this,neg_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with x hx
    rw [← Finset.sum_mul]
    have htr : ∑ i, ⟪T x i,e i⟫ = 0 :=
      (Finset.sum_congr rfl fun i _ => real_inner_comm _ _).trans hx.1
    rw [htr,zero_mul]
    rfl


end Planar.LV
