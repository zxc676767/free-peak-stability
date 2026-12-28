import BBGBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBG
open Dimension ND NP NJ BAV
variable {n : ℕ} {ε u v t r : ℝ}


theorem basis_rank_one {ι : Type*} [Fintype ι] (f : Space n →ₗ[ℝ] ℝ)
    (e : Basis ι ℝ (Space n)) (j : ι) :
    LinearMap.det (LinearMap.id + f.smulRight (e j)) = 1 + f (e j) := by
  let A : Matrix ι ι ℝ := 1
  let c : ι → ℝ := fun i => A j i + f (e i)
  have h : LinearMap.toMatrix e e (LinearMap.id + f.smulRight (e j)) =
      A.updateRow j (∑ k, (c k) • A k) := by
    ext a b
    rw [map_add,LinearMap.toMatrix_id,Matrix.add_apply,LinearMap.toMatrix_apply,
      LinearMap.smulRight_apply,map_smul,e.repr_self]
    by_cases ha : a=j
    · subst a
      simp [A,Matrix.one_apply,c,Finset.sum_apply]
    simp [A,Matrix.updateRow_ne ha,Finsupp.single_apply,ha,Ne.symm ha]
  rw [←LinearMap.det_toMatrix e,h,Matrix.det_updateRow_sum]
  simp [c,A]

theorem rank_one_det (f : Space n →ₗ[ℝ] ℝ) (w : Space n) :
    LinearMap.det (LinearMap.id + f.smulRight w) = 1 + f w := by
  by_cases hw : w=0
  · simp [hw]
  have hi : LinearIndepOn ℝ id {w} := (linearIndepOn_singleton_iff ℝ).mpr hw
  let e := Basis.extend hi
  letI := IsNoetherian.fintypeBasisIndex e
  simpa only [e,Basis.extend_apply_self] using basis_rank_one f e ⟨w,Basis.subset_extend hi (mem_singleton w)⟩

def pivot (n : ℕ) (ε : ℝ) := corner n (ε/(n:ℝ))

theorem pivot_total (hn : 1<n) (ε : ℝ) : total n (pivot n ε)=ε := by
  rw [pivot,total_corner,mul_div_cancel₀ _ (by exact_mod_cast (show n≠0 by omega))]

def skew (n : ℕ) (ε u : ℝ) : Space n →ₗ[ℝ] Space n :=
  LinearMap.id + (total n).toLinearMap.smulRight ((-u⁻¹) • pivot n ε)

theorem skew_det (hn : 1<n) (ε u : ℝ) : LinearMap.det (skew n ε u)=1-ε/u := by
  rw [skew,rank_one_det]
  change 1 + total n ((-u⁻¹) • pivot n ε) = _
  rw [map_smul,pivot_total hn,smul_eq_mul]
  ring

def slide (n : ℕ) (ε u : ℝ) (q : Space n) := q+(1-total n q/u) • pivot n ε

theorem slide_volume (hn : 1<n) (hε : 0<ε) (hu : ε<u) (S : Set (Space n)) :
    volume.real (slide n ε u '' S) = (1-ε/u)*volume.real S := by
  have he : slide n ε u '' S = (fun x => pivot n ε+x) '' (skew n ε u '' S) := by
    rw [image_image]
    apply image_congr
    intro x _
    change x+(1-total n x/u) • pivot n ε = pivot n ε + (x + total n x • ((-u⁻¹) • pivot n ε))
    rw [smul_smul,sub_smul,one_smul,div_eq_mul_inv,mul_neg,neg_smul]
    abel
  have hv : 0≤1-ε/u := sub_nonneg.mpr ((div_le_one (hε.trans hu)).mpr hu.le)
  rw [he,PR.vol_translate,Measure.real,Measure.addHaar_image_linearMap,skew_det hn,
    abs_of_nonneg hv,ENNReal.toReal_mul,ENNReal.toReal_ofReal hv]
  rfl

end Planar.BBG