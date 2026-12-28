import IACTrace
import IACSpatialNear
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}
open KY
variable {A : ℝ} {D : Dual n → ℝ}
variable {R : ℝ} {g : Space n → ℝ}

theorem field_square [Nontrivial (Space n)] (hk : PR.Solid K) (hi : 0∈interior K)
    (hc : Continuous D) : MemLp (field K D) 2 (σ n) := by
  obtain ⟨M,hM⟩ := (bodyPolar_compact hi).exists_bound_of_continuousOn hc.continuousOn
  exact (field_integrable hk hi hc (A:=M) (fun p hp => by
    rw [←Real.norm_eq_abs]; exact hM p hp)).1

theorem spatial_square [Nontrivial (Space n)] (hk : PR.Solid K) (hi : 0∈interior K)
    (x : Space n) (hc : Continuous D) (hgc : Continuous g) :
    MemLp (spatial_field K x D g) 2 (σ n) := by
  have hr : Continuous (radial K) := LD.rep_cont (chart hk hi)
  have hv : Continuous (fun ω : Dir n => g (radial K ω • ω.1-x)) :=
    hgc.comp ((hr.smul continuous_subtype_val).sub continuous_const)
  have hm : AEMeasurable (spatial_field K x D g) (σ n) :=
    (hc.measurable.comp_aemeasurable (nu_meas K 0)).mul hv.aemeasurable
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨N,hN⟩ := (bodyPolar_compact hi).exists_bound_of_continuousOn hc.continuousOn
  refine (memLp_const (|N| * |M|)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [sphere_touch hk hi] with ω hω
  rw [spatial_field,norm_mul]
  exact mul_le_mul ((hN _ (fun _ hy => (sup_mem hk hy _).trans_eq hω.support)).trans
    (le_abs_self _)) ((hM ω (mem_univ _)).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)

end Planar.IAC
