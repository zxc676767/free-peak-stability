import FSControl
import FSSmall

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

variable {δ η r : ℝ} {f g : Space 1 → ℝ}
open V.Free

variable {F : ℕ → Space 1 → ℝ} (X : ∀ i, Chart s (F i))
variable (he : Tendsto (fun i => V.errorV s (F i)) atTop (𝓝[>] 0))
include X he

theorem rates :
    (∀ᶠ i in atTop, (X i).h<1 ∧ 0≤(X i).c) ∧
    Tendsto (fun i => (X i).c) atTop (𝓝 0) ∧
    Tendsto (fun i => (X i).rate/V.errorV s (F i)) atTop (𝓝 ((1+s)/2)) := by
  obtain ⟨C,hc,hc'⟩ := calibration (X 0).hs
  exact rate_limit (X 0).hs hc _ (fun i => (X i).q) (fun i => (X i).d)
    (fun i => (X i).h) he (fun i => hc' (X i))

theorem rates_upper (hδ : 0<δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop,
      FP.dist s (F i) + r*(X i).tailCost δ ≤ (X i).rate := by
  obtain ⟨r,hr,hr'⟩ := uniform_gap (X 0).hs hδ
  obtain ⟨hh,hc,_⟩ := rates X he
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (V.Flat.small_param s)
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [hh,hc.eventually (gt_mem_nhds ha)] with i hi hi'
  exact (X i).upper_gap hi.1 hi.2 (fun h => ha' ⟨h,hi'⟩) hr'

theorem rates_lower (hb : 0 < b) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      (1-2*b)*(X i).rate - 2*(X i).tailCost δ ≤ FP.dist s (F i) := by
  have hs := (X 0).hs
  obtain ⟨hh,hc,hr⟩ := rates X he
  have ht : Tendsto (fun i => (X i).rate) atTop (𝓝 0) := by
    have hx := hr.mul (tendsto_nhdsWithin_iff.mp he).1
    rw [mul_zero] at hx
    refine hx.congr' ?_
    filter_upwards [he.eventually self_mem_nhdsWithin] with i hi
    exact div_mul_cancel₀ _ (show 0 < V.errorV s (F i) from hi).ne'
  have hu := ht.const_mul (FL.factor 1 s)
  rw [mul_zero] at hu
  filter_upwards [self_mem_nhdsWithin,near_early hs (show (1-b)/2 < 1/2 by linarith),
    small_constants hs hb] with δ hd hl hz
  obtain ⟨a,ha,ha'⟩ := hz
  filter_upwards [hh,hc.eventually (gt_mem_nhds ha),
    hu.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with i hi hi' hu'
  obtain ⟨h₁,h₂,h₃⟩ := ha' _ hi.2 hi'
  exact (X i).pressure_bound hi.1 hi.2 h₁ hd hb hu'.le hl h₂ h₃

end Planar.FS
