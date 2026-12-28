import LRBasis

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical Pointwise InnerProductSpace
namespace Planar.LR
open Dimension
variable {n : ℕ} {C S : Set (Space n)} {X Y : Space n → Space n}

theorem det_product {L M : Op n} {e : OrthonormalBasis (Fin n) ℝ (Space n)}
    {r : Fin n → ℝ} (ht : ∀ i, L (e i) = r i • e i)
    (hm : ∀ i, M (e i) = (2-r i) • e i)
    (hb : ∀ i, r i ∈ Icc (0:ℝ) 2) :
    let d := min |L.det| |M.det|
    0 ≤ 1-d^2 ∧ ∀ i, (r i-1)^2 ≤ 1-d^2 := by
  intro d
  let w := fun i => r i * (2-r i)
  have hn (i) : 0 ≤ w i := mul_nonneg (hb i).1 (sub_nonneg.mpr (hb i).2)
  have hu (i) : w i ≤ 1 := by unfold w; nlinarith only [sq_nonneg (r i-1)]
  have hl : 0 ≤ L.det := by rw [det_diag ht]; exact Finset.prod_nonneg (fun i _ => (hb i).1)
  have hk : 0 ≤ M.det := by
    rw [det_diag hm]
    exact Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hb i).2)
  have h : d^2 ≤ ∏ i, w i := by
    unfold d w
    rw [abs_of_nonneg hl,abs_of_nonneg hk,Finset.prod_mul_distrib,← det_diag ht,
      ← det_diag hm,pow_two]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hl hk) hl
  refine ⟨sub_nonneg.mpr (h.trans (Finset.prod_le_one (fun i _ => hn i) (fun i _ => hu i))),?_⟩
  intro i
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h
  have hi : d^2 ≤ w i := h.trans (mul_le_of_le_one_right (hn i)
    (Finset.prod_le_one (fun j _ => hn j) (fun j _ => hu j)))
  unfold w at hi
  linarith only [hi]

/-- Pointwise spectral estimate, with the operator norm and no dimension loss. -/
theorem det_bound {L M : Op n} (hl : ‖L‖ ≤ 2) (hm : ‖M‖ ≤ 2)
    (he : ∀ x, L x + M x = (2:ℝ) • x)
    (hs : ∀ u v, ⟪L u, v⟫_ℝ = ⟪u, L v⟫_ℝ) :
    min |L.det| |M.det| + ‖L - ContinuousLinearMap.id ℝ (Space n)‖^2 / 2 ≤ 1 := by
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
  obtain ⟨hp,hk⟩ := det_product ht hu hb
  have hv := norm_diag ht hs hp hk
  linarith only [hv,sq_nonneg (min |L.det| |M.det|-1)]

end Planar.LR
