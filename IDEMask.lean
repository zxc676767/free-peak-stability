import IDEAngle
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IDE
open Ref YH ICZ
variable {n : ℕ} {s c d r h u v t b e P Q Z : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R B V : Ω → ℝ} {C : Set Ω}

def contactMass (μ : Measure Ω) (C : Set Ω) (R : Ω → ℝ) :=
  YJ.minus (μ.restrict C) R

theorem split (hR : Integrable R μ) (hC : MeasurableSet C) :
    YJ.minus (μ.restrict Cᶜ) R + YJ.minus (μ.restrict C) R = YJ.minus μ R := by
  rw [add_comm]
  exact integral_add_compl hC hR.neg.pos_part

theorem comparison (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hR : Integrable R μ)
    {D : Set Ω} (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hle : contactMass μ C R ≤ contactMass μ D R) :
    value n s μ C R ≤ value n s μ D R ∧
      (value n s μ C R = value n s μ D R ↔ contactMass μ C R = contactMass μ D R) := by
  have hh := (split hR hC).trans (split hR hD).symm
  unfold contactMass at *
  unfold value
  rcases hle.eq_or_lt with he|he
  · rw [he] at hh ⊢
    simp only [add_right_cancel hh,le_refl,eq_self_iff_true,and_self]
  · have hg := gap hn hs (YJ.plus_nn μ R) (YJ.minus_nn _ _) (YJ.minus_nn _ _)
      (YJ.minus_nn _ _) (YJ.minus_nn _ _) hh he
    exact ⟨hg.le,iff_of_false hg.ne he.ne⟩

theorem free (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hR : Integrable R μ) (hC : MeasurableSet C) :
    YJ.score n s (YJ.plus μ R) (YJ.minus μ R) ≤ value n s μ C R ∧
      (YJ.score n s (YJ.plus μ R) (YJ.minus μ R) = value n s μ C R ↔ contactMass μ C R=0) := by
  have hz : contactMass μ ∅ R = 0 := by simp [contactMass,YJ.minus]
  have he : value n s μ ∅ R = YJ.score n s (YJ.plus μ R) (YJ.minus μ R) := by
    unfold value
    unfold contactMass at hz
    rw [hz,base,compl_empty,Measure.restrict_univ]
  have hu := comparison hn hs hR MeasurableSet.empty hC (hz.trans_le (YJ.minus_nn _ _))
  rw [he,hz,eq_comm (a:=0)] at hu
  exact hu

theorem mass_iff (hR : Integrable R μ) :
    contactMass μ C R = 0 ↔ ∀ᵐ ω ∂μ.restrict C, 0≤R ω := by
  unfold contactMass YJ.minus
  erw [integral_eq_zero_iff_of_nonneg (fun ω => le_max_right _ _) hR.neg.pos_part.integrableOn]
  apply eventually_congr
  filter_upwards with ω
  change max (-R ω) 0=0 ↔ 0≤R ω
  rw [max_eq_right_iff,neg_nonpos]

theorem mass_le (hR : Integrable R μ) {D : Set Ω} (h : C ≤ᵐ[μ] D) :
    contactMass μ C R ≤ contactMass μ D R := by
  unfold contactMass YJ.minus
  exact integral_mono_measure (Measure.restrict_mono_ae h) (Eventually.of_forall (fun _ =>
    le_max_right _ _)) hR.neg.pos_part.integrableOn

end Planar.IDE