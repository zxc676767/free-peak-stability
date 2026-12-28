import LDField
import LDTV

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open KY
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "dim" => Module.finrank ℝ
local notation "R₊" => Ioi (0 : ℝ)
local notation "S" => sphere (0:E) 1

variable {K : Profile μ} {G H F : ℕ → Profile μ}
    {δ a : ℕ → ℝ} {b : ℕ → E} {A B : ℝ}

theorem field_bound (hF : closeTo K F) (hG : closeTo K G)
    (hδ : ∀ j, 0<δ j)
    (hB : ∀ᶠ j in atTop, ‖b j‖ ≤ A ∧ |a j| ≤ A)
    (hc : ∀ᶠ j in atTop, cost μ (F j).body (G j).body ≤ B * δ j) :
    ∃ C>0, ∀ᶠ j in atTop,
      (∫ ω, |affineField K (F j) (G j) (δ j) (a j) (b j) ω| ∂μ.toSphere) ≤ C := by
  obtain ⟨D,hD⟩ := correction_bound K A
  let d := ∫ _ : S, D ∂μ.toSphere
  refine ⟨2*|B|+|d|+1,by positivity,?_⟩
  filter_upwards [hB,hc,relative_error false hF hG (by norm_num : (0:ℝ)<1/2)]
    with j hj hj' he
  have h₁ : total false K (F j) (G j)/δ j ≤ 2*B := by
    rw [div_le_iff₀ (hδ j)]
    linarith only [hj',(abs_le.mp he.2).1]
  have h₂ : (∫ ω, |correction K (a j) (b j) ω| ∂μ.toSphere) ≤ d := by
    exact integral_mono_ae (correction_int K _ _).abs (integrable_const D)
      (hD.mono fun _ h => h _ _ hj.1 hj.2)
  let U := fun ω => term false K (F j) (G j) ω/δ j
  have hu : Integrable U μ.toSphere := (term_int false K _ _).div_const _
  have hv : (∫ ω, |U ω| ∂μ.toSphere) = total false K (F j) (G j)/δ j := by
    simp only [U,total,abs_div,abs_of_pos (hδ j),integral_div]
  have ht := integral_mono (field_int K (F j) (G j) (δ j) (a j) (b j)).abs
    (hu.abs.add (correction_int K (a j) (b j)).abs)
    (fun ω => abs_sub (U ω) (correction K (a j) (b j) ω))
  rw [integral_add' hu.abs (correction_int K (a j) (b j)).abs,hv] at ht
  exact ht.trans (by linarith only [h₁,h₂,le_abs_self B,le_abs_self d])

open Dimension ND Ref BP BL PR
variable {n : ℕ} {m y t : ℝ} {f g : ℕ → Space n → ℝ}
    {P : ℕ → ℝ → ℝ}

set_option maxHeartbeats 800000 in
/-- The abstract TV chart follows from the geometric affine image relation
    and the cost of the *untranslated* comparison.  In particular,
    no radial differentiability assumption or first-variation estimate
    for the moving trial is needed. -/
theorem admit_of_affine [NeZero n] {K : Shape n} {F G H : ℕ → Shape n}
    {z b : ℕ → Space n} {u : ℕ → ℝ}
    (hF : closeTo K F) (hG : closeTo K G)
    (hδ : ∀ j, 0<δ j) (hd : Tendsto δ atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 t))
    (hB : ∀ᶠ j in atTop, ‖b j‖ ≤ A ∧ |a j| ≤ A)
    (hc : ∀ᶠ j in atTop, cost volume (F j).body (G j).body ≤ B * δ j)
    (hh : ∀ᶠ j in atTop, Trial (G j) (H j) (δ j) (a j) (b j))
    (hr : ∀ᶠ j in atTop, 0<u j ∧ Chart m y (u j) (z j) (f j) (F j) ∧
      Chart m y (u j) (z j) (g j) (H j) ∧
      P j y = (m*Real.exp (-y)*t^n)*(∫ ω,
        |affineField K (F j) (G j) (δ j) (a j) (b j) ω| ∂σ n)) :
    Admits m y δ f g P := by
  obtain ⟨C,hC,h₀⟩ := field_bound hF hG hδ hB hc
  have hH := (trial_near hG hδ hd hB hh).1
  refine ⟨false,K,F,H,z,u,t,C,fun j => affineField K (F j) (G j) (δ j) (a j) (b j),
    hF,hH,hu,hC,fun j => field_int K _ _ _ _ _,?_,field_error F hG hδ hd hB hh⟩
  filter_upwards [hr,h₀] with j hj h
  exact ⟨hj.1,hj.2.1,hj.2.2.1,h,hj.2.2.2⟩

end Planar.LD

