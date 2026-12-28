import IACCut
import YKNormal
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

/-- Evaluation at the moving old radial normal. -/
def field (C : Set (Space n)) (D : Dual n → ℝ) (ω : Dir n) := D (nu C 0 ω)

theorem field_bound [Nontrivial (Space n)] (hs : PR.Solid C) (hz : 0∈interior C)
    (hb : ∀ p∈bodyPolar C, |D p|≤A) :
    ∀ᵐ ω ∂σ n, |field C D ω|≤A := by
  filter_upwards [sphere_touch hs hz] with ω hw
  exact hb _ (fun _ hy => (sup_mem hs hy _).trans_eq hw.support)

theorem field_integrable [Nontrivial (Space n)] (hs : PR.Solid C) (hz : 0∈interior C)
    (hc : Continuous D) (hb : ∀ p∈bodyPolar C, |D p|≤A) :
    MemLp (field C D) 2 (σ n) ∧ (∫ ω, |field C D ω| ∂σ n) ≤ ∫ _ : Dir n, A ∂σ n := by
  have hm : AEMeasurable (field C D) (σ n) :=
    hc.measurable.comp_aemeasurable (nu_meas C 0)
  have he := field_bound hs hz hb
  have hi : MemLp (field C D) 2 (σ n) := by
    refine (memLp_const A).mono' hm.aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using he
  exact ⟨hi,integral_mono_ae (hi.integrable (by norm_num)).abs (integrable_const _) he⟩

theorem violation_integrable [Nontrivial (Space n)] (hs : PR.Solid C) (hz : 0∈interior C)
    (hf : MemLp F 2 (σ n)) (x : Space n) (δ : ℝ) :
    Integrable (violation C x δ F) (σ n) := by
  have hi : Integrable (fun ω => nu C 0 ω x) (σ n) := by
    refine ((YK.move_mem hs hz 0 x).integrable (by norm_num)).congr ?_
    exact Eventually.of_forall fun ω => zero_add _
  exact (((hi.sub (integrable_const 1)).div_const δ).sub
    (hf.integrable (by norm_num))).pos_part

theorem cut_cap [Nontrivial (Space n)] (hs : PR.Solid C) (hz : 0∈interior C)
    (ht : PR.Solid (cut C δ D)) :
    ∀ᵐ ω ∂σ n, supVal (cut C δ D) (nu C 0 ω) ≤ 1+δ*field C D ω := by
  filter_upwards [sphere_touch hs hz] with ω hw
  obtain ⟨x,hx,he,_⟩ := sup_bound ht (nu C 0 ω)
  rw [he]
  exact hx _ (fun _ hy => (sup_mem hs hy _).trans_eq hw.support)

end Planar.IAC
