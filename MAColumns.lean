import MAWeight
import MAWeak

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


abbrev Mat (n : ℕ) := PiLp 2 (fun _ : Fin n => Space n)
abbrev Fields (n : ℕ) := Lp (Mat n) 2 (volume : Measure (Space n))

def cols (L : Op n) : Mat n :=
  (WithLp.equiv 2 (Fin n → Space n)).symm
    (fun i => L ((EuclideanSpace.basisFun (Fin n) ℝ) i))

theorem cols_cont : Continuous (cols (n:=n)) := by
  apply (PiLp.continuous_equiv_symm 2 (fun _ : Fin n => Space n)).comp
  apply continuous_pi
  intro i
  exact continuous_id.clm_apply continuous_const

theorem cols_sq (L : Op n) : ‖cols L‖^2 = hs2 L :=
  PiLp.norm_sq_eq_of_L2 _ _

theorem cols_sub (L M : Op n) : cols L - cols M = cols (L-M) := rfl

theorem cols_le (L : Op n) : ‖cols L‖ ≤ Real.sqrt n * ‖L‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),cols_sq,mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hs2_op L

theorem field_sq (u : Fields n) : ‖u‖^2 = ∫ x, ‖u x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem field_exists {f : Space n → Op n} {D : ℝ}
    (hc : MeasurableSet C) (hm : Measurable f)
    (hi : IntegrableOn (fun x => hs2 (f x)) C)
    (he : (∫ x in C, hs2 (f x)) ≤ D) :
    ∃ u : Fields n, ‖u‖^2 ≤ D ∧ u =ᵐ[volume] C.indicator (fun x => cols (f x)) := by
  letI : MeasurableSpace (Mat n) := borel _
  letI : BorelSpace (Mat n) := ⟨rfl⟩
  have hp : MemLp (C.indicator (fun x => cols (f x))) 2 (volume : Measure (Space n)) := by
    rw [memLp_indicator_iff_restrict hc]
    refine (memLp_two_iff_integrable_sq_norm
      (cols_cont.measurable.comp hm).aestronglyMeasurable).mpr ?_
    simp only [Function.comp_apply,cols_sq]
    exact hi
  refine ⟨hp.toLp _,?_,hp.coeFn_toLp⟩
  rw [field_sq]
  refine le_trans (le_of_eq ?_) he
  rw [← integral_indicator hc]
  apply integral_congr_ae
  filter_upwards [hp.coeFn_toLp] with x hx
  rw [hx]
  by_cases ht : x∈C
  · rw [indicator_of_mem ht,indicator_of_mem ht,cols_sq]
  simp [ht]

end Planar.LV

