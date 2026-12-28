import KMExact
import KMUpper

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

variable {η ρ : ℝ} {z : E} {i : Face}

def cmpPeak (γ η : ℝ) := M (lawFn 0 γ)*Real.exp (γ*η)

theorem input_iff (hg : 0 ≤ γ) (η t : ℝ) (x : E) :
    x ∈ model γ η t ↔ cmpPeak γ η*Real.exp (-t) ≤ lawFn 0 γ x := by
  obtain ⟨h,hp,_⟩ := normalized (by norm_num : 0 < 1+3*(0:ℝ)) hg
  rw [cmpPeak,hp,mul_assoc,← Real.exp_add,show γ*η + -t = -(t-γ*η) by ring]
  by_cases he : 0 ≤ t-γ*η
  · rw [model,mem_setOf_eq,and_iff_right he,lawFn,lev (one_div_pos.mpr
      (mass_pos (by norm_num) hg)) he]
    simp [T]
  have hl := (h.M_eq.2 x).trans_eq hp
  have ht := lt_mul_of_one_lt_right (one_div_pos.mpr (mass_pos
    (by norm_num : 0 < 1+3*(0:ℝ)) hg)) (Real.one_lt_exp_iff.mpr (neg_pos.mpr (not_le.mp he)))
  simp only [model,mem_setOf_eq,he,false_and,not_le.mpr (hl.trans_lt ht)]

def diff (F : Set E) (γ η : ℝ) (z : E) (p : ℝ → E) (L : ℝ) (q : ℝ × ℝ) :=
  volume.real (input γ η z p L q.1 q.2) - area F p L q.1

theorem diff_meas (hF : IsCompact F) (hp : Continuous p) (hg : 0 ≤ γ) (z : E) (η L : ℝ) :
    Measurable (diff F γ η z p L) := by
  have hf := (normalized (by norm_num : 0 < 1+3*(0:ℝ)) hg).1
  let S : Set ((ℝ × ℝ) × ℝ) := {q | q.2 ∈ input γ η z p L q.1.1 q.1.2}
  let W : Set ((ℝ × ℝ) × ℝ) := {q | q.2 ∈ window F p L q.1.1}
  have ha : MeasurableSet S := by
    simp only [S,input,mem_inter_iff,mem_setOf_eq,input_iff hg,setOf_and]
    exact (measurableSet_Icc.preimage measurable_snd).inter
      (measurableSet_le (by fun_prop) (hf.usc.measurable.comp
        (show Measurable (fun q : (ℝ × ℝ) × ℝ => γ • z + (q.1.1*q.1.2) • p q.2) by fun_prop)))
  have hb : MeasurableSet W :=
    (measurableSet_Icc.preimage measurable_snd).inter (hF.measurableSet.preimage
      (show Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.1 • p q.2) by fun_prop))
  have ha' : Measurable (fun q => volume.real (Prod.mk q ⁻¹' S)) :=
    (measurable_measure_prodMk_left ha).ennreal_toReal
  have hb' : Measurable (fun q => volume.real (Prod.mk q ⁻¹' W)) :=
    (measurable_measure_prodMk_left hb).ennreal_toReal
  exact ha'.sub hb'

theorem diff_bound (F : Set E) (γ η : ℝ) (z : E) (p : ℝ → E) (hL : 0 ≤ L) (q : ℝ × ℝ) :
    |diff F γ η z p L q| ≤ 2*L := by
  have hi := measureReal_mono (μ:=volume)
    (show input γ η z p L q.1 q.2 ⊆ Icc (-L) L from inter_subset_left) isCompact_Icc.measure_lt_top.ne
  rw [Real.volume_real_Icc,max_eq_left (by linarith : 0 ≤ L - -L)] at hi
  have ha : 0 ≤ volume.real (input γ η z p L q.1 q.2) := measureReal_nonneg
  have hb := abs_le.mp (window_bound F p hL q.1)
  rw [diff,abs_le]
  constructor <;> linarith
end Planar.JW.Patch
