import LVDiv

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


/-- Squared Hilbert–Schmidt norm in the standard orthonormal basis. -/
def hs2 (L : Op n) : ℝ := ∑ i, ‖L ((EuclideanSpace.basisFun (Fin n) ℝ) i)‖^2

theorem hs2_nonneg (L : Op n) : 0 ≤ hs2 L :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hs2_cont : Continuous (hs2 (n:=n)) := by unfold hs2;fun_prop

theorem hs2_smul (a : ℝ) (L : Op n) : hs2 (a • L) = a^2*hs2 L := by
  simp only [hs2,ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,Finset.mul_sum]

theorem hs2_op (L : Op n) : hs2 L ≤ n*‖L‖^2 := by
  have h (i : Fin n) : ‖L ((EuclideanSpace.basisFun (Fin n) ℝ) i)‖ ≤ ‖L‖ := by
    refine (L.le_opNorm _).trans ?_
    rw [OrthonormalBasis.norm_eq_one,mul_one]
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)).trans_eq ?_
  simp

theorem hs2_diag {L : Op n} {e : OrthonormalBasis (Fin n) ℝ (Space n)}
    {r : Fin n → ℝ} (ht : ∀ i, L (e i) = r i • e i)
    (hs : ∀ u v, ⟪L u, v⟫ = ⟪u, L v⟫) :
    hs2 L = ∑ i, (r i)^2 := by
  have h (i) : (L.comp L) (e i) = (r i)^2 • e i := by
    rw [ContinuousLinearMap.comp_apply,ht,map_smul,ht,smul_smul,pow_two]
  rw [← tr_diag h]
  unfold hs2 tr
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [ContinuousLinearMap.comp_apply,← hs,real_inner_self_eq_norm_sq]

theorem det_hs {L M : Op n} (hl : ‖L‖ ≤ 2) (hm : ‖M‖ ≤ 2)
    (he : ∀ x, L x + M x = (2:ℝ) • x)
    (hs : ∀ u v, ⟪L u, v⟫ = ⟪u, L v⟫) :
    min |L.det| |M.det| ≤ Real.exp (-(hs2 (L - ContinuousLinearMap.id ℝ (Space n)))/2) := by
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
  have hv (i) : (L - ContinuousLinearMap.id ℝ (Space n)) (e i) = (r i-1) • e i := by
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,ht,sub_smul,one_smul]
  have hs' (u v) : ⟪(L - ContinuousLinearMap.id ℝ (Space n)) u,v⟫ =
      ⟪u,(L - ContinuousLinearMap.id ℝ (Space n)) v⟫ := by
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
      inner_sub_left,inner_sub_right,hs]
  have hl' : 0 ≤ L.det := by rw [det_diag ht]; exact Finset.prod_nonneg (fun i _ => (hb i).1)
  have hm' : 0 ≤ M.det := by
    rw [det_diag hu]
    exact Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hb i).2)
  rw [abs_of_nonneg hl',abs_of_nonneg hm',hs2_diag hv hs']
  apply (sq_le_sq₀ (le_min hl' hm') (Real.exp_pos _).le).mp
  rw [pow_two,pow_two,← Real.exp_add,add_halves,← Finset.sum_neg_distrib,Real.exp_sum]
  refine (mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hl' hm') hl').trans ?_
  rw [det_diag ht,det_diag hu,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun i _ => mul_nonneg (hb i).1 (sub_nonneg.mpr (hb i).2))
    (fun i _ => by linarith only [Real.add_one_le_exp (-((r i-1)^2))])

end Planar.LV

