import BBGDet
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBG
open Dimension ND NP NJ BAV
variable {n : ℕ} {ε u v t r : ℝ}


theorem slide_sum (hn : 1<n) (q : Space n) (ε u : ℝ) (hu : 0<u) :
    total n (slide n ε u q)=ε + ((u-ε)/u)*total n q := by
  rw [slide,map_add,map_smul,smul_eq_mul,pivot_total hn]
  field_simp
  ring

theorem slide_deficit (hn : 1<n) (q : Space n) (ε u : ℝ) (hu : 0<u) :
    u - total n (slide n ε u q) = (u-ε)*(1-total n q/u) := by
  rw [slide_sum hn q ε u hu]
  ring

theorem slide_tail (hn : 1<n) (q : Space n) (hε : 0<ε) (hu : ε<u) (v : ℝ) :
    total n (slide n ε u q) < v ↔ total n q < u*(v-ε)/(u-ε) := by
  have hp := hε.trans hu
  have he : u*(v-ε)/(u-ε) = (v-ε)/((u-ε)/u) := by
    rw [div_div_eq_mul_div,mul_comm]
  rw [slide_sum hn _ _ _ hp,he,lt_div_iff₀' (div_pos (sub_pos.mpr hu) hp)]
  constructor <;> intro h <;> linarith only [h]

theorem slide_edge (hn : 1<n) (q : Space n) (hε : 0<ε) (hu : ε<u) (i : Fin n) :
    (u-ε) * slide n ε u q i - ε/(n:ℝ) * (u-total n (slide n ε u q)) = (u-ε)*q i := by
  rw [slide_deficit hn _ _ _ (hε.trans hu)]
  change (u-ε)*(q i+(1-total n q/u)*(ε/(n:ℝ))) - _ = _
  ring

theorem slide_onto (hn : 1<n) (hε : 0<ε) (hu : ε<u) (y : Space n) :
    ∃ q, slide n ε u q = y := by
  let a := (u-total n y)/(u-ε)
  let q := y - a • pivot n ε
  have he : 1-total n q/u = a := by
    rw [show q=y-a • pivot n ε from rfl,map_sub,map_smul,smul_eq_mul,pivot_total hn]
    have hp := hε.trans hu
    have hl := sub_pos.mpr hu
    unfold a
    field_simp
    ring
  refine ⟨q,?_⟩
  rw [slide,he]
  exact sub_add_cancel _ _

theorem slide_set (hn : 1<n) (hε : 0<ε) (hu : ε<u) (hv : v≤u) :
    capPyrOpen n ε u v = slide n ε u '' simplex n (u*(v-ε)/(u-ε)) := by
  have hp := hε.trans hu
  have hl := sub_pos.mpr hu
  ext y
  constructor
  · intro h
    obtain ⟨q,rfl⟩ := slide_onto hn hε hu y
    refine ⟨q,⟨fun i => ?_,(slide_tail hn q hε hu v).mp h.2.2.1⟩,rfl⟩
    have he := sub_nonneg.mpr (h.2.2.2 i)
    rw [slide_edge hn q hε hu i] at he
    exact nonneg_of_mul_nonneg_right he hl
  rintro ⟨q,hq,rfl⟩
  have hs := (slide_tail hn q hε hu v).mpr hq.2
  have he (i : Fin n) : (ε/(n:ℝ))*(u-total n (slide n ε u q)) ≤ (u-ε)*slide n ε u q i := by
    apply sub_nonneg.mp
    rw [slide_edge hn q hε hu i]
    exact mul_nonneg hl.le (hq.1 i)
  refine ⟨fun i => ?_,?_,hs,fun i => he i⟩
  · exact nonneg_of_mul_nonneg_right
      ((mul_nonneg (by positivity) (sub_nonneg.mpr (hs.le.trans hv))).trans (he i)) hl
  rw [slide_sum hn q ε u hp]
  apply le_add_of_nonneg_right
  apply mul_nonneg (div_nonneg hl.le hp.le)
  rw [total_apply]
  exact Finset.sum_nonneg fun i _ => hq.1 i

end Planar.BBG