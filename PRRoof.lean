import PRCont
import NDLaw

/-! Reconstruct a density from all of its positive log levels. The
supremum includes zero for points outside the positive set. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.PR
open Ref CX
variable {s : ℝ} {F : ℝ → ℝ}
open Dimension
variable {n : ℕ} {m t : ℝ} {x : Space n}

def heights (m : ℝ) (F : ℝ → ℝ) (x : Space n) :=
  insert 0 {r : ℝ | ∃ t > 0, ‖x‖ ≤ F t ∧ r = m * Real.exp (-t)}

def roof (m : ℝ) (F : ℝ → ℝ) (x : Space n) := sSup (heights m F x)

theorem heights_upper (hm : 0 < m) (F : ℝ → ℝ) (x : Space n) :
    m ∈ upperBounds (heights m F x) := by
  rintro r (rfl|⟨t,ht,_,rfl⟩)
  · exact hm.le
  · exact mul_le_of_le_one_right hm.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))

theorem roof_max (hm : 0 < m) (F : ℝ → ℝ) (x : Space n) :
    0 ≤ roof m F x ∧ roof m F x ≤ m :=
  ⟨le_csSup ⟨_,heights_upper hm F x⟩ (mem_insert _ _),
    csSup_le ⟨_,mem_insert _ _⟩ (heights_upper hm F x)⟩

theorem roof_ge (hm : 0 < m) (ht : 0 < t) (hx : ‖x‖ ≤ F t) :
    m * Real.exp (-t) ≤ roof m F x :=
  le_csSup ⟨_,heights_upper hm F x⟩ (Or.inr ⟨t,ht,hx,rfl⟩)

theorem roof_level (hm : 0 < m) (h : Arc s F) (ht : 0 < t) :
    m * Real.exp (-t) ≤ roof m F x ↔ ‖x‖ ≤ F t := by
  refine ⟨fun hu => ?_,roof_ge hm ht⟩
  have hc := (cont h).continuousAt (isOpen_Ioi.mem_nhds ht)
  apply ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi t)))
  filter_upwards [self_mem_nhdsWithin] with u htu
  have hh : m * Real.exp (-u) < roof m F x :=
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg htu)) hm).trans_le hu
  obtain ⟨r,hr,hlt⟩ := exists_lt_of_lt_csSup (show (heights m F x).Nonempty from
    ⟨_,mem_insert _ _⟩) hh
  rcases hr with rfl|⟨v,hv,hx,rfl⟩
  · exact False.elim (not_lt.mpr (mul_pos hm (Real.exp_pos _)).le hlt)
  have hvu := neg_lt_neg_iff.mp (Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left hlt hm.le))
  exact hx.trans (h.mono hv (ht.trans htu) hvu.le)

theorem roof_zero (hm : 0 < m) (h : Arc s F) :
    roof m F (0 : Space n) = m := by
  refine le_antisymm (roof_max hm F _).2 ?_
  have hc : Continuous (fun t : ℝ => m * Real.exp (-t)) := by fun_prop
  have ht : Tendsto (fun t : ℝ => m * Real.exp (-t)) (𝓝[>] 0) (𝓝 m) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact roof_ge hm ht (by rw [norm_zero]; exact (h.pos t ht).le)

theorem roof_M (hm : 0 < m) (h : Arc s F) :
    M (roof m F : Space n → ℝ) = m :=
  IsGreatest.csSup_eq ⟨⟨0,roof_zero hm h⟩,by
    rintro _ ⟨x,rfl⟩; exact (roof_max hm F x).2⟩

theorem roof_levels (hm : 0 < m) (h : Arc s F) (ht : 0 < t) :
    ND.level (roof m F : Space n → ℝ) t = Metric.closedBall 0 (F t) := by
  ext x
  simp only [ND.level,mem_setOf_eq,roof_M hm h,roof_level hm h ht,
    Metric.mem_closedBall,dist_zero_right]

theorem roof_usc (hm : 0 < m) (h : Arc s F) :
    UpperSemicontinuous (roof m F : Space n → ℝ) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro c
  by_cases hc : c ≤ 0
  · have he : (roof m F : Space n → ℝ) ⁻¹' Ici c = univ :=
      eq_univ_of_forall fun x => hc.trans (roof_max hm F x).1
    rw [he]
    exact isClosed_univ
  by_cases hcm : c ≤ m
  · let y := Real.log (m/c)
    have hc' : 0 < c := not_le.mp hc
    have hy : 0 ≤ y := Real.log_nonneg ((one_le_div hc').mpr hcm)
    have he : m * Real.exp (-y) = c := by
      rw [Real.exp_neg,Real.exp_log (div_pos hm hc'),inv_div,mul_div_cancel₀ _ hm.ne']
    have e : (roof m F : Space n → ℝ) ⁻¹' Ici c =
        ⋂ t ∈ Ioi y, Metric.closedBall 0 (F t) := by
      ext x
      simp only [mem_preimage,mem_Ici,mem_iInter,Metric.mem_closedBall,dist_zero_right]
      constructor
      · intro hx t ht
        apply (roof_level hm h (hy.trans_lt ht)).mp
        apply le_trans _ hx
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (neg_le_neg (show y < t from ht).le)) hm.le).trans_eq he
      intro hx
      have hc₀ : Continuous (fun t : ℝ => m * Real.exp (-t)) := by fun_prop
      have hl := (hc₀.tendsto y).mono_left (nhdsWithin_le_nhds (s:=Ioi y))
      rw [he] at hl
      exact le_of_tendsto hl (Eventually.mono self_mem_nhdsWithin
        (fun t ht => roof_ge hm (hy.trans_lt ht) (hx t ht)))
    rw [e]
    exact isClosed_iInter (fun _ => isClosed_iInter (fun _ => Metric.isClosed_closedBall))
  · have he : (roof m F : Space n → ℝ) ⁻¹' Ici c = ∅ :=
      eq_empty_of_forall_not_mem fun x hx => hcm (le_trans hx (roof_max hm F x).2)
    rw [he]
    exact isClosed_empty

theorem log_level (hm : 0 < m) {u : ℝ} (hu : 0 < u) (t : ℝ) :
    m * Real.exp (-t) ≤ u ↔ Real.log (m/u) ≤ t := by
  rw [← Real.log_le_log_iff (mul_pos hm (Real.exp_pos _)) hu,
    Real.log_mul hm.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_div hm.ne' hu.ne']
  constructor <;> intro h <;> linarith

end Planar.PR