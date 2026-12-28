import LDChart
import LDIntegrate

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open Dimension ND Ref BP BL PR

variable {n : ℕ} {a y s : ℝ} {f g : ℕ → Space n → ℝ}
    {δ : ℕ → ℝ} {A R : ℕ → ℝ → ℝ} {W : ℝ → ℝ}

abbrev σ (n : ℕ) := (volume : Measure (Space n)).toSphere
abbrev Shape (n : ℕ) := Profile (volume : Measure (Space n))
abbrev Directions (n : ℕ) := sphere (0:Space n) 1

/-- A chart at a *fixed* height. The trial and input sets, center,
    scale and residual field can all vary with the sequence. -/
def Admits (a y : ℝ) (δ : ℕ → ℝ) (f g : ℕ → Space n → ℝ)
    (A : ℕ → ℝ → ℝ) : Prop :=
  ∃ (dual : Bool) (K : Shape n) (G H : ℕ → Shape n)
      (z : ℕ → Space n) (b : ℕ → ℝ) (t B : ℝ) (D : ℕ → Directions n → ℝ),
    closeTo K G ∧ closeTo K H ∧ Tendsto b atTop (𝓝 t) ∧ 0<B ∧
    (∀ j, Integrable (D j) (σ n)) ∧
    (∀ᶠ j in atTop, 0<b j ∧ Chart a y (b j) (z j) (f j) (G j) ∧
      Chart a y (b j) (z j) (g j) (H j) ∧
      (∫ ω, |D j ω| ∂σ n) ≤ B ∧
      A j y = (a*Real.exp (-y)*t^n)*(∫ ω, |D j ω| ∂σ n)) ∧
    Tendsto (fun j => ∫ ω, |term dual K (G j) (H j) ω/δ j-D j ω|
        ∂σ n) atTop (𝓝 0)

theorem Admits.layer [NeZero n] (ha : 0<a) (hδ : ∀ j, 0<δ j)
    (h : Admits a y δ f g A) :
    Tendsto (fun j => HI.gap a (f j) (g j) y/δ j - A j y) atTop (𝓝 0) := by
  obtain ⟨dual,K,G,H,z,b,t,B,D,hG,hH,hb,hB,hi,hj,he⟩ := h
  have hq : ∀ᶠ j in atTop, (∫ ω, |D j ω| ∂σ n) ≤ B :=
    hj.mono fun _ h => h.2.2.2.1
  have hu := cost_to_field dual hG hH hδ hB hi hq he
  have hv := scaled_sum (B:=B) hu ((hb.pow n).const_mul (a*Real.exp (-y))) (by
    filter_upwards [hq] with j h
    rwa [abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))])
  refine hv.congr' ?_
  filter_upwards [hj] with j h
  rw [chart_gap ha h.1 h.2.1 h.2.2.1,h.2.2.2.2,mul_div_assoc]

def Above (a y : ℝ) (f g : ℕ → Space n → ℝ) (A : ℕ → ℝ → ℝ) :=
  ∀ᶠ j in atTop, A j y = 0 ∧ ∀ x,
    f j x < a*Real.exp (-y) ∧ g j x < a*Real.exp (-y)

theorem Above.layer (h : Above a y f g A) (δ : ℕ → ℝ) :
    Tendsto (fun j => HI.gap a (f j) (g j) y/δ j - A j y) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with j hj
  have he (x : Space n) :
      |PR.layer a (f j) (y,x)-PR.layer a (g j) (y,x)| = 0 := by
    simp [PR.layer,not_le.mpr (hj.2 x).1,not_le.mpr (hj.2 x).2]
  simp only [HI.gap,he,integral_zero,hj.1,zero_div,sub_self]

/-- First-order TV passage from actual laws.  Angular convergence only
    has to be proved separately at almost every height. -/
theorem tv_of_charts [NeZero n] (ha : 0<a) (hδ : ∀ j, 0<δ j)
    (hf : ∀ j, Law s (f j)) (hg : ∀ j, Law s (g j))
    (hi : ∀ j, Integrable (A j)) (hw : Integrable W)
    (hr : ∀ j, Integrable (R j))
    (hs : Tendsto (fun j => ∫ y, R j y) atTop (𝓝 0))
    (he : ∀ j, ∀ᵐ y, HI.gap a (f j) (g j) y/δ j + |A j y| ≤
        |W y|+R j y ∧ 0 ≤ R j y)
    (hp : ∀ᵐ y, Admits a y δ f g A ∨ Above a y f g A) :
    Tendsto (fun j => 2*tv (f j) (g j)/δ j - ∫ y, A j y) atTop (𝓝 0) := by
  refine tv_of_layers ha hf hg hi hw hr hs ?_ ?_
  · intro j
    filter_upwards [he j] with y hy
    have h := div_nonneg (HI.gap_nn a (f j) (g j) y) (hδ j).le
    exact ⟨(abs_sub _ _).trans (by rw [abs_of_nonneg h];exact hy.1),hy.2⟩
  filter_upwards [hp] with y hy
  exact hy.elim (Admits.layer ha hδ) (fun h => h.layer δ)

end Planar.LD

