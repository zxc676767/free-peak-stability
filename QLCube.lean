import QLJac

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QL
variable {k : ℕ} {D e x y t a b : ℝ}

def box (k : ℕ) (x : ℝ) : Set (Fin k → ℝ) := {y | ∀ i, y i ∈ Icc 0 x}

theorem box_eq (k : ℕ) (x : ℝ) : box k x = univ.pi (fun _ => Icc 0 x) := by
  ext y
  simp only [box,Set.mem_pi,mem_setOf_eq,Set.mem_univ,true_implies]

theorem box_meas (k : ℕ) (x : ℝ) : MeasurableSet (box k x) := by
  rw [box_eq]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem cube_box (k : ℕ) : Center.cube k = volume.restrict (box k 1) := by
  rw [box_eq,volume_pi,Measure.restrict_pi_pi,Center.cube,unitM,
    Measure.restrict_congr_set Ioo_ae_eq_Icc]

theorem pre_box (k : ℕ) (hx : 0 < x) :
    (fun y : Fin k → ℝ => x • y) ⁻¹' box k x = box k 1 := by
  ext y
  change (∀ i, x*y i ∈ Icc 0 x) ↔ ∀ i, y i ∈ Icc 0 1
  refine forall_congr' fun i => and_congr (mul_nonneg_iff_of_pos_left hx) ?_
  simpa only [mul_one] using (mul_le_mul_iff_of_pos_left hx : x*y i ≤ x*1 ↔ y i ≤ 1)

theorem scaled_cube (k : ℕ) (hx : 0 < x) :
    (Center.cube k).map (fun y => x • y) =
      ENNReal.ofReal ((x^k)⁻¹) • volume.restrict (box k x) := by
  ext S hS
  rw [Measure.map_apply (by fun_prop) hS,cube_box,Measure.restrict_apply
    ((show Measurable (fun y : Fin k → ℝ => x • y) by fun_prop) hS),← pre_box k hx,← preimage_inter,
    Measure.addHaar_preimage_smul _ hx.ne',Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply hS]
  simp [Module.finrank_pi,abs_of_pos (inv_pos.mpr (pow_pos hx k))]

theorem unif_map (k : ℕ) :
    (Measure.pi fun _ : Fin k => CX.noise).map (unif k) = Center.cube k := by
  haveI : IsProbabilityMeasure unitM := ⟨by simp [unitM,Real.volume_Ioo]⟩
  symm
  apply Measure.pi_eq
  intro s hs
  have hp : (unif k) ⁻¹' univ.pi s =
      univ.pi fun i => (fun x => Real.exp (-x)) ⁻¹' s i := by
    ext z
    simp [Set.mem_pi,unif]
  rw [Measure.map_apply (unif_cont k).measurable (MeasurableSet.univ_pi hs),hp,Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← Measure.map_apply (by fun_prop) (hs i),exp_map]

end Planar.QL
