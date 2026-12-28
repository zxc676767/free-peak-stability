import BAVCut
import LLBox

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAV
open Dimension ND NP NJ Ref
variable {m n : ℕ} {s ε η τ y : ℝ} {K P : Set (Space n)} {p : Space n}

def simplex (n : ℕ) (r : ℝ) := {x : Space n | (∀ i, 0≤x i) ∧ total n x<r}
variable {r : ℝ}

theorem simplex_meas (n : ℕ) (r : ℝ) : MeasurableSet (simplex n r) := by
  have h : simplex n r = (⋂ i, {x : Space n | 0≤axis i x}) ∩ {x | total n x<r} := by
    ext x
    simp only [simplex,mem_inter_iff,mem_setOf,mem_iInter,axis_apply]
  rw [h]
  exact (MeasurableSet.iInter fun i => (isClosed_le continuous_const
    (axis i).continuous).measurableSet).inter (isOpen_lt (total n).continuous continuous_const).measurableSet

theorem coord_lt {x : Space n} (hx : x∈simplex n r) (i : Fin n) : x i<r := by
  have h : (∑ j, x j)<r := by rw [←total_apply];exact hx.2
  exact (Finset.single_le_sum (f:=fun j => x j) (fun j _ => hx.1 j)
    (Finset.mem_univ i)).trans_lt h

theorem simplex_scale (n : ℕ) (hr : 0<r) : simplex n r=r • simplex n 1 := by
  ext x
  constructor
  · intro hx
    refine ⟨r⁻¹ • x,⟨fun i => mul_nonneg (inv_pos.mpr hr).le (hx.1 i),?_⟩,
      smul_inv_smul₀ hr.ne' _⟩
    rw [map_smul,smul_eq_mul,inv_mul_lt_iff₀ hr,mul_one]
    exact hx.2
  rintro ⟨x,hx,rfl⟩
  exact ⟨fun i => mul_nonneg hr.le (hx.1 i),by
    rw [map_smul,smul_eq_mul]
    exact mul_lt_of_lt_one_right hr hx.2⟩

theorem simplex_section (n : ℕ) (t : ℝ) :
    {x : Space n | (LL.coord n).symm (x,t)∈simplex (n+1) 1} =
      if t∈Ico (0:ℝ) 1 then simplex n (1-t) else ∅ := by
  ext x
  let y := (LL.coord n).symm (x,t)
  have h₀ : y 0=t := by rw [←LL.coord_head y]; simp [y]
  have h₁ (i : Fin n) : y i.succ=x i := by rw [←LL.coord_tail y i];simp [y]
  have h₂ : total (n+1) y=t+total n x := by
    simp only [total_apply,Fin.sum_univ_succ,h₀,h₁]
  change y∈simplex (n+1) 1 ↔ _
  simp only [simplex,mem_setOf_eq,h₂,Fin.forall_fin_succ,h₀,h₁]
  split
  · next ht =>
      exact ⟨fun h => ⟨h.1.2,by linarith only [h.2]⟩,
        fun h => ⟨⟨ht.1,h.1⟩,by linarith only [h.2]⟩⟩
  next ht =>
    simp only [mem_empty_iff_false,iff_false]
    intro hh
    have h₃ : 0≤total n x := by
      rw [total_apply]
      exact Finset.sum_nonneg fun i _ => hh.1.2 i
    exact ht ⟨hh.1.1,by linarith only [hh.2,h₃]⟩

theorem simplex_succ (n : ℕ) :
    volume.real (simplex (n+1) 1) = 1/((n:ℝ)+1)*volume.real (simplex n 1) := by
  let S := (LL.coord n).symm ⁻¹' simplex (n+1) 1
  have hm : MeasurableSet S := (simplex_meas _ _).preimage (LL.coord n).symm.continuous.measurable
  have hf : volume S<⊤ := by
    unfold S
    rw [(LL.coord_mp n).measure_preimage (simplex_meas _ _).nullMeasurableSet]
    have hh : simplex (n+1) 1 ⊆ HB.rect (n:=n+1) (fun _ => 0) (fun _ => 1) :=
      fun _ hx i => ⟨hx.1 i,(coord_lt hx i).le⟩
    exact (measure_mono hh).trans_lt (HB.rect_compact _ _).measure_lt_top
  let f := S.indicator (fun _ => (1:ℝ))
  have hi : Integrable f ((volume : Measure (Space n)).prod volume) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const.mpr (Or.inr hf))
  have h₁ : (∫ p, f p) = volume.real (simplex (n+1) 1) := by
    rw [show f=S.indicator (fun _ => (1:ℝ)) from rfl,integral_indicator_const _ hm,
      smul_eq_mul,mul_one]
    exact (LL.coord_mp n).measureReal_preimage (simplex_meas _ _).nullMeasurableSet
  have h₂ : (fun t : ℝ => ∫ x : Space n, f (x,t)) =
      (Ico (0:ℝ) 1).indicator (fun t => (1-t)^n*volume.real (simplex n 1)) := by
    ext t
    have hs : (fun x : Space n => f (x,t)) =
        {x : Space n | (LL.coord n).symm (x,t) ∈ simplex (n+1) 1}.indicator (fun _ => (1:ℝ)) := rfl
    rw [hs,simplex_section]
    by_cases ht : t∈Ico (0:ℝ) 1
    · rw [if_pos ht,indicator_of_mem ht,integral_indicator_const _ (simplex_meas _ _),
        smul_eq_mul,mul_one,simplex_scale n (sub_pos.mpr ht.2),NI.smul_volume _ (sub_nonneg.mpr ht.2.le)]
    rw [if_neg ht,indicator_of_not_mem ht,indicator_empty,integral_zero]
  rw [←h₁,Measure.volume_eq_prod,integral_prod_symm _ hi,h₂,integral_indicator measurableSet_Ico,
    integral_mul_const,←integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^n),sub_self,sub_zero,
    integral_pow,zero_pow (by omega : n+1 ≠ 0),one_pow,sub_zero]

end Planar.BAV