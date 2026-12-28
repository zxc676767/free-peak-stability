import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KA

/-- The uniform probability measure on the closed unit interval. -/
abbrev μ : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

abbrev π₂ : Measure (ℝ × ℝ) := μ.prod μ

instance uniform : IsProbabilityMeasure μ :=
  ⟨by rw [μ,Measure.restrict_apply_univ,Real.volume_Icc]; norm_num⟩

theorem in_unit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc

theorem pair_unit : ∀ᵐ p ∂π₂, p.1 ∈ Icc (0:ℝ) 1 ∧ p.2 ∈ Icc (0:ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae in_unit).and
    (Measure.quasiMeasurePreserving_snd.ae in_unit)

abbrev blend (t : ℝ) (p : ℝ × ℝ) := (1-t)*p.1+t*p.2

variable {F G : ℝ → ℝ} {t : ℝ}

theorem blend_measurable (t : ℝ) : Measurable (blend t) :=
  (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)

theorem blend_mem (ht : t ∈ Icc (0:ℝ) 1) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    (1-t)*x+t*y ∈ Icc (0:ℝ) 1 := by
  have h := sub_nonneg.mpr ht.2
  refine ⟨add_nonneg (mul_nonneg h hx.1) (mul_nonneg ht.1 hy.1),?_⟩
  exact (add_le_add (mul_le_of_le_one_right h hx.2)
    (mul_le_of_le_one_right ht.1 hy.2)).trans_eq (sub_add_cancel _ _)

theorem map_swap (t : ℝ) : π₂.map (blend (1-t)) = π₂.map (blend t) := by
  have h : blend (1-t) = blend t ∘ Prod.swap := by
    ext x
    simp [blend,add_comm]
  rw [h,← Measure.map_map (blend_measurable _) measurable_swap,π₂,Measure.prod_swap]

private theorem affine_section (ht : t ∈ Icc (0:ℝ) 1)
    (hs : t < 1) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1)
    {S : Set ℝ} (hS : MeasurableSet S) :
    μ ((fun x => (1-t)*x+t*y) ⁻¹' S) ≤ ENNReal.ofReal ((1-t)⁻¹) * μ S := by
  have hp := sub_pos.mpr hs
  have hm : Measurable (fun x : ℝ => (1-t)*x+t*y) :=
    (measurable_const.mul measurable_id).add measurable_const
  rw [μ,Measure.restrict_apply (hm hS),Measure.restrict_apply hS]
  let A := (fun u => u+t*y) ⁻¹' (S ∩ Icc (0:ℝ) 1)
  have sub : ((fun x => (1-t)*x+t*y) ⁻¹' S) ∩ Icc (0:ℝ) 1 ⊆
      (fun x => (1-t)*x) ⁻¹' A := fun _ hx => ⟨hx.1,blend_mem ht hx.2 hy⟩
  refine (measure_mono sub).trans_eq ?_
  rw [Real.volume_preimage_mul_left hp.ne',abs_of_pos (inv_pos.mpr hp)]
  unfold A
  rw [measure_preimage_add_right]

/-- A pushforward inequality requiring no extra global
measurability assumption on the eventual integrand. -/
theorem map_left (ht : t ∈ Icc (0:ℝ) 1) (hs : t < 1) :
    π₂.map (blend t) ≤ ENNReal.ofReal ((1-t)⁻¹) • μ := by
  rw [Measure.le_iff]
  intro S hS
  rw [Measure.map_apply (blend_measurable _) hS,π₂,
    Measure.prod_apply_symm ((blend_measurable t) hS),Measure.smul_apply,smul_eq_mul]
  have ht' : (∫⁻ _ : ℝ, ENNReal.ofReal ((1-t)⁻¹) * μ S ∂μ) =
      ENNReal.ofReal ((1-t)⁻¹) * μ S := by simp
  refine (lintegral_mono_ae ?_).trans_eq ht'
  filter_upwards [in_unit] with y hy
  exact affine_section ht hs hy hS

theorem map_right (ht : t ∈ Icc (0:ℝ) 1) (hs : 0 < t) :
    π₂.map (blend t) ≤ ENNReal.ofReal (t⁻¹) • μ := by
  have h := map_left (t:=1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    (sub_lt_self _ hs)
  rwa [map_swap,sub_sub_cancel] at h

theorem map_bound (ht : t ∈ Icc (0:ℝ) 1) :
    π₂.map (blend t) ≤ ENNReal.ofReal ((max t (1-t))⁻¹) • μ := by
  rcases le_total t (1-t) with h|h
  · rw [max_eq_right h]
    exact map_left ht (by linarith)
  · rw [max_eq_left h]
    exact map_right ht (by linarith)

end Planar.KA

