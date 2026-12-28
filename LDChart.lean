import LDLinear
import HIHeight

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open Dimension ND Ref BP BL PR

variable {n : ℕ} {a t y s : ℝ} {f g : Space n → ℝ}

/-- The actual superlevel set at a common height after a translation
    and positive rescaling. Neither peak needs to equal a. -/
def Chart (a y t : ℝ) (z : Space n) (f : Space n → ℝ) (G : Profile (volume : Measure (Space n))) :=
  ∀ x, a*Real.exp (-y) ≤ f (z+t • x) ↔ x ∈ G.body

theorem chart_layer {z : Space n} {G : Profile (volume : Measure (Space n))} (h : Chart a y t z f G) (x : Space n) :
    layer a f (y,z+t • x) = a*Real.exp (-y) * bit G.body x := by
  by_cases h₁ : x ∈ G.body
  · simp [layer,(h x).mpr h₁,bit,h₁]
  simp [layer,mt (h x).mp h₁,bit,h₁]

theorem chart_gap {z : Space n} {G H : Profile (volume : Measure (Space n))} (ha : 0<a) (ht : 0<t)
    (hg : Chart a y t z f G) (hh : Chart a y t z g H) :
    HI.gap a f g y = (a*Real.exp (-y)*t^n) * cost (volume : Measure (Space n)) G.body H.body := by
  let F := fun x : Space n => |layer a f (y,x)-layer a g (y,x)|
  have hm := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n)) (fun x => F (z+x)) t (hR:=ht.le)
  rw [integral_add_left_eq_self,smul_eq_mul,show Module.finrank ℝ (Space n) = n by
    simp [Space]] at hm
  have he (x : Space n) : F (z+t • x) =
      a*Real.exp (-y)*|bit G.body x-bit H.body x| := by
    unfold F
    rw [chart_layer hg,chart_layer hh,← mul_sub,abs_mul,
      abs_of_pos (mul_pos ha (Real.exp_pos _))]
  simp_rw [he,integral_const_mul] at hm
  change _ * cost (volume : Measure (Space n)) G.body H.body = _ * HI.gap a f g y at hm
  rw [mul_right_comm,hm,mul_right_comm,inv_mul_cancel₀ (pow_pos ht n).ne',one_mul]

theorem abs_diff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) :
    |(∫ ω, |u ω| ∂μ)-(∫ ω, |v ω| ∂μ)| ≤ ∫ ω, |u ω-v ω| ∂μ := by
  rw [← integral_sub hu.abs hv.abs]
  exact abs_integral_le_integral_abs.trans (integral_mono
    (hu.abs.sub hv.abs).abs (hu.sub hv).abs fun _ => abs_abs_sub_abs_le_abs_sub _ _)

variable {K : Profile (volume : Measure (Space n))} {G H : ℕ → Profile (volume : Measure (Space n))}
  {δ : ℕ → ℝ} {B : ℝ} {D : ℕ → sphere (0:Space n) 1 → ℝ}

set_option maxHeartbeats 800000 in
/-- Reduction to an arbitrary L¹ approximation to the angular field.
    D may vary and concentrate with j. -/
theorem cost_to_field [NeZero n] (dual : Bool)
    (hG : closeTo K G) (hH : closeTo K H)
    (hδ : ∀ j, 0<δ j) (hb : 0<B)
    (hi : ∀ j, Integrable (D j) (volume : Measure (Space n)).toSphere)
    (hD : ∀ᶠ j in atTop, (∫ ω, |D j ω| ∂(volume : Measure (Space n)).toSphere) ≤ B)
    (he : Tendsto (fun j => ∫ ω, |term dual K (G j) (H j) ω/δ j-D j ω|
        ∂(volume : Measure (Space n)).toSphere) atTop (𝓝 0)) :
    Tendsto (fun j => cost (volume : Measure (Space n)) (G j).body (H j).body/δ j -
      (∫ ω, |D j ω| ∂(volume : Measure (Space n)).toSphere)) atTop (𝓝 0) := by
  have hu (j : ℕ) : |total dual K (G j) (H j)/δ j -
      (∫ ω, |D j ω| ∂(volume : Measure (Space n)).toSphere)| ≤
      ∫ ω, |term dual K (G j) (H j) ω/δ j-D j ω| ∂(volume : Measure (Space n)).toSphere := by
    have h := Planar.LD.abs_diff ((term_int dual K (G j) (H j)).div_const (δ j)) (hi j)
    simp only [abs_div,abs_of_pos (hδ j),integral_div] at h
    exact h
  have hl : Tendsto (fun j => total dual K (G j) (H j)/δ j -
      (∫ ω, |D j ω| ∂(volume : Measure (Space n)).toSphere)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) hu he
  have hb' : ∀ᶠ j in atTop, total dual K (G j) (H j) ≤ (B+1)*δ j := by
    filter_upwards [hD,hl.eventually_lt_const zero_lt_one] with j h₁ h₂
    rw [← div_le_iff₀ (hδ j)]
    linarith only [h₁,h₂]
  have hh := (variation dual hG hH (Eventually.of_forall hδ) (by positivity) hb').2
  simp only [sub_div] at hh
  simpa only [sub_add_sub_cancel,add_zero] using hh.add hl

end Planar.LD

