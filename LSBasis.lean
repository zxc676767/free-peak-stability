import FPBase
noncomputable section
open MeasureTheory Set Filter Metric Module
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LS
open Dimension
variable {n : ℕ} {A B C : Set (Space n)} {x y z : Space n} {r : ℝ}

abbrev frame (n : ℕ) : Basis (Fin n) ℝ (Space n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

theorem det_continuous (b : Basis (Fin n) ℝ (Space n)) :
    Continuous (fun v => |b.det v|) := by
  simp_rw [Basis.det_apply]
  refine Continuous.abs (Continuous.matrix_det ?_)
  refine continuous_matrix fun i j => ?_
  exact (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)

theorem frame_mem (h0 : (0:Space n) ∈ interior C) :
    ∃ b : Basis (Fin n) ℝ (Space n), ∀ i, b i ∈ C := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let b := frame n
  have hh (_i : Fin n) : IsUnit (r/2) := isUnit_iff_ne_zero.mpr (by positivity)
  refine ⟨b.isUnitSMul (w:=fun _ => r/2) hh,?_⟩
  intro i
  apply hs
  rw [Basis.isUnitSMul_apply,mem_ball]
  change dist ((r/2) • (EuclideanSpace.basisFun (Fin n) ℝ i)) 0 < r
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity : 0≤r/2),
    (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one]
  linarith only [hr]

theorem extremal_basis (hc : IsCompact C) (h0 : (0:Space n) ∈ interior C) :
    ∃ b : Basis (Fin n) ℝ (Space n), (∀ i, b i ∈ C) ∧
      ∀ x∈C, ∀ i, |b.coord i x| ≤ 1 := by
  let b := frame n
  obtain ⟨a,ha⟩ := frame_mem h0
  have hm : IsCompact (univ.pi (fun _ : Fin n => C)) := isCompact_univ_pi (fun _ => hc)
  have he : (⇑a) ∈ univ.pi (fun _ : Fin n => C) := fun i _ => ha i
  obtain ⟨v,hv,hmax⟩ := hm.exists_isMaxOn ⟨_,he⟩ (det_continuous b).continuousOn
  have hd : 0 < |b.det v| := (abs_pos.mpr (b.isUnit_det a).ne_zero).trans_le (hmax he)
  obtain ⟨hli,hsp⟩ := (is_basis_iff_det b).mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp hd))
  refine ⟨Basis.mk hli hsp.ge, fun i => by rw [Basis.coe_mk];exact hv i (mem_univ _),?_⟩
  intro x hx i
  have hu : Function.update v i x ∈ univ.pi (fun _ : Fin n => C) := by
    intro j hj
    by_cases he' : j=i
    · rw [he',Function.update_self];exact hx
    · simpa [he'] using hv j hj
  apply (mul_le_mul_left hd).mp
  rw [mul_one,← abs_mul]
  change |(b.det v • (Basis.mk hli hsp.ge).coord i) x| ≤ |b.det v|
  rw [b.det_smul_mk_coord_eq_det_update]
  exact hmax hu

end Planar.LS
