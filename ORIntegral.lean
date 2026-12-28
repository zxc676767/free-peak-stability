import ORScalar
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}

variable [Nontrivial (Space n)]
variable {F : Dir n → ℝ}

theorem integrable_loss (ha : PR.Solid A) (hb : PR.Solid B)
    (hc : PR.Solid C) (hz : 0∈interior C) (hw : Good 2 F) (d : ℝ) :
    Integrable (OQ.loss 2 C A B 0 d F) (σ n) := by
  obtain ⟨_,M,hM,he,_⟩ := (constant_near C).normals hc (fun _ => hc) hz
  obtain ⟨R,hR⟩ := (constant_near A).support_bound ha (fun _ => ha) hM
  obtain ⟨S,hS⟩ := (constant_near B).support_bound hb (fun _ => hb) hM
  obtain ⟨_,hr,hs⟩ := (hR.and hS).exists
  have h₁ := (sup_cont hb.compact).measurable.comp_aemeasurable (nu_meas C 0)
  have h₂ := (sup_cont ha.compact).measurable.comp_aemeasurable (nu_meas C 0)
  have hm : AEStronglyMeasurable (OQ.loss 2 C A B 0 d F) (σ n) :=
    (continuous_abs.measurable.comp_aemeasurable
      (((h₁.sub h₂).div aemeasurable_const).sub hw.1)).aestronglyMeasurable.pow 2
  refine (hw.2 ((S+R)/|d|)).mono' hm ?_
  filter_upwards [he] with ω hω
  rw [Real.norm_eq_abs,OQ.loss,abs_pow,abs_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (abs_sub ..).trans (add_le_add ?_ le_rfl)
  rw [abs_div]
  exact div_le_div_of_nonneg_right ((abs_sub ..).trans
    (add_le_add (hs _ hω) (hr _ hω))) (abs_nonneg _)

omit [Nontrivial (Space n)] in
theorem sq_int (h : Good 2 F) : Integrable (fun ω => F ω ^ 2) (σ n) := by
  simpa only [zero_add,sq_abs] using h.2 0

end Planar.OR
