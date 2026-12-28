import LVMain

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


def tr (L : Op n) := ∑ i, ⟪(EuclideanSpace.basisFun (Fin n) ℝ) i,
  L ((EuclideanSpace.basisFun (Fin n) ℝ) i)⟫

theorem tr_diag {L : Op n} {e : OrthonormalBasis (Fin n) ℝ (Space n)}
    {r : Fin n → ℝ} (ht : ∀ i, L (e i) = r i • e i) :
    tr L = ∑ i, r i := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have he (x : Space n) : ⟪x, L x⟫ = ∑ i, r i * (⟪e i,x⟫ * ⟪x,e i⟫) := by
    have h := congrArg L (e.sum_repr' x).symm
    rw [h,map_sum,inner_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_smul,ht,real_inner_smul_right,real_inner_smul_right]
    ring
  change ∑ i, ⟪b i,L (b i)⟫ = _
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Finset.mul_sum,b.sum_inner_mul_inner,real_inner_self_eq_norm_sq,e.norm_eq_one,
    one_pow,mul_one]

theorem prod_sum {r : Fin n → ℝ} {d : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hd : d ≤ ∏ i, r i) (hd' : 0 ≤ d) (hu : d ≤ 1) :
    (n:ℝ) - ∑ i, r i ≤ (n+1:ℝ)*(1-d) := by
  let a := (n:ℝ) - ∑ i, r i
  have he : d ≤ Real.exp (-a) := by
    rw [show -a = ∑ i, (r i-1) by simp [a,Finset.sum_sub_distrib],Real.exp_sum]
    exact hd.trans (Finset.prod_le_prod (fun i _ => hr i)
      (fun i _ => by linarith only [Real.add_one_le_exp (r i-1)]))
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) hd'
  have hi := mul_le_mul_of_nonneg_right he (Real.exp_pos a).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hi
  have hj : a ≤ (n:ℝ) := sub_le_self _ (Finset.sum_nonneg fun i _ => hr i)
  change a ≤ _
  linarith only [hh,hi,mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr hu)]

theorem trace_bound {L M : Op n} (hl : ‖L‖ ≤ 2) (hm : ‖M‖ ≤ 2)
    (he : ∀ x, L x + M x = (2:ℝ) • x)
    (hs : ∀ u v, ⟪L u, v⟫ = ⟪u, L v⟫) :
    |tr (L - ContinuousLinearMap.id ℝ (Space n))| ≤
      (n+1:ℝ)*(1-min |L.det| |M.det|) := by
  have h : L.toLinearMap.IsSymmetric := hs
  have hn : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  let e := h.eigenvectorBasis hn
  let r := h.eigenvalues hn
  have ht (i) : L (e i) = r i • e i := h.apply_eigenvectorBasis hn i
  have hu (i) : M (e i) = (2-r i) • e i := by
    rw [sub_smul,← ht,← he,add_sub_cancel_left]
  have hb (i) : r i ∈ Icc (0:ℝ) 2 := by
    have hx := L.le_opNorm (e i)
    have hy := M.le_opNorm (e i)
    rw [ht,norm_smul,e.norm_eq_one,mul_one,mul_one,Real.norm_eq_abs] at hx
    rw [hu,norm_smul,e.norm_eq_one,mul_one,mul_one,Real.norm_eq_abs] at hy
    exact ⟨by linarith only [(abs_le.mp (hy.trans hm)).2],(abs_le.mp (hx.trans hl)).2⟩
  let d := min |L.det| |M.det|
  have hd : 0 ≤ d := le_min (abs_nonneg _) (abs_nonneg _)
  have hd' : d ≤ 1 := by
    unfold d
    linarith only [det_bound hl hm he hs,sq_nonneg (‖L - ContinuousLinearMap.id ℝ (Space n)‖)]
  have hv (i) : (L - ContinuousLinearMap.id ℝ (Space n)) (e i) = (r i-1) • e i := by
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,ht,sub_smul,one_smul]
  have hl' : d ≤ ∏ i, r i := by
    refine (min_le_left _ _).trans ?_
    rw [det_diag ht,abs_of_nonneg (Finset.prod_nonneg fun i _ => (hb i).1)]
  have hm' : d ≤ ∏ i, (2-r i) := by
    refine (min_le_right _ _).trans ?_
    rw [det_diag hu,abs_of_nonneg (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hb i).2)]
  have h₁ := prod_sum (fun i => (hb i).1) hl' hd hd'
  have h₂ := prod_sum (fun i => sub_nonneg.mpr (hb i).2) hm' hd hd'
  rw [tr_diag hv,abs_le]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h₂ ⊢
  unfold d at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

end Planar.LV

