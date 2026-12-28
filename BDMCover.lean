import BDDBase
import BCPSize
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDM
open Dimension HG
variable {n : ℕ} {u v w A B C d β r : ℝ} {K P Q U : Set (Space n)}
  {x a : Space n} {W : ℝ → Set (Space n)}

/-- The compact set of all first order displacements fits in a dilate
of K centered at an interior point. No interior condition at zero is used. -/
theorem enclose (hk : PR.Solid K) (hz : 0∈K) (hp : PR.Solid P) (β : ℝ) (x : Space n) :
    ∃ A : ℝ, 0<A ∧ ∃ a : Space n,
      ∀ z∈P ∪ BL.shell K x β, a+A⁻¹ • z∈K := by
  obtain ⟨a,ha⟩ := hk.interior_nonempty
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  have hc := hp.compact.union (BL.shell_compact hk x β)
  have hne : (P ∪ BL.shell K x β).Nonempty := ⟨_,Or.inr ⟨0,hz,rfl⟩⟩
  obtain ⟨b,_,hm⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
  let A := ‖b‖/r+1
  have hA : 0<A := by unfold A; positivity
  refine ⟨A,hA,a,?_⟩
  intro z hz'
  apply hb
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hA),inv_mul_lt_iff₀ hA]
  refine (show ‖z‖≤‖b‖ from hm hz').trans_lt ?_
  unfold A
  rw [add_mul,div_mul_cancel₀ _ hr.ne',one_mul]
  exact lt_add_of_pos_right _ hr

theorem cover (hk : PR.Solid K) (hA : 0<A) (ha : ∀ z∈Q, a+A⁻¹ • z∈K)
    (hu : 0<u) (hd : 0<d) :
    u • K+d • Q ⊆ BL.shell K (-((A*d) • a)) (u+A*d) := by
  rintro _ ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
  have hd' := mul_pos hA hd
  have ht := add_pos hu hd'
  refine ⟨_,hk.convex hy (ha z hz) (div_pos hu ht).le (div_pos hd' ht).le
    (by rw [←add_div,div_self ht.ne']),?_⟩
  dsimp only
  rw [smul_add,smul_smul,smul_smul (u+A*d),mul_div_cancel₀ _ ht.ne',
    mul_div_cancel₀ _ ht.ne',smul_add,smul_smul,show A*d*A⁻¹=d by field_simp]
  abel

theorem include_shell (K : Set (Space n)) (x : Space n) (u d β : ℝ) :
    BDD.shell K (d • x) (u+β*d) ⊆ u • K+d • BL.shell K x β := by
  by_cases ht : 0<u+β*d
  · rw [BDD.shell_pos _ _ ht]
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨_,Set.smul_mem_smul_set hy,_,Set.smul_mem_smul_set
      (show x+β • y∈BL.shell K x β from ⟨y,hy,rfl⟩),?_⟩
    dsimp only
    rw [add_smul,smul_add,smul_smul,mul_comm d β]
    abel
  rw [BDD.shell_nonpos _ _ (not_lt.mp ht)]
  exact empty_subset _

theorem lower_volume (hk : PR.Solid K) (hp : PR.Solid P) (hu : 0<u) (d : ℝ) :
    u^n*volume.real K≤volume.real (u • K+d • P) := by
  obtain ⟨z,hz⟩ := hp.nonempty
  have hi : BL.shell K (d • z) u ⊆ u • K+d • P := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,Set.smul_mem_smul_set hy,_,Set.smul_mem_smul_set hz,add_comm _ _⟩
  rw [←BL.shell_vol K (d • z) hu.le]
  exact measureReal_mono hi ((hk.compact.smul u).add (hp.compact.smul d)).measure_lt_top.ne

end Planar.BDM
