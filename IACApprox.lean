import IACNear
import IACPower
import IACDefect
import IACBudget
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

variable {E : Dir n → ℝ}

theorem perturbed_budget [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hz : ∀ j, 0∈interior (S j)) (hS : Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hx : x∈K) (hZ : Tendsto Z atTop (𝓝 x))
    (ha : 0<A) (hsmall : ∀ j, d j*A<1/2)
    (hc : Continuous D) (hb : ∀ j, ∀ p∈bodyPolar (S j), |D p|≤A)
    (he : MemLp E 2 (σ n)) (he₀ : ∀ᵐ ω ∂σ n, 0≤E ω)
    (hv : Tendsto (fun j => ∫ ω, violation (S j) (Z j) (d j) (field (S j) D+E) ω ∂σ n)
      atTop (𝓝 0)) :
    ∀ e>0, ∀ᶠ j in atTop, volume.real
      (adjoin (cut (S j) (d j) D) (Z j) \ cut (S j) (d j) D)/d j < (∫ ω, power K ω*E ω ∂σ n)+e := by
  choose hh hw hp using fun j => realize (hs j) (hz j) (hd j) ha (hsmall j) hc (hb j)
  have hH := cut_near hk hs hz hS hd ht ha hsmall hb
  have hf := fun j => field_integrable (hs j) (hz j) hc (hb j)
  have hiE := he.integrable (by norm_num)
  have hf' (j : ℕ) : MemLp (field (S j) D+E) 2 (σ n) ∧
      (∫ ω, |(field (S j) D+E) ω| ∂σ n) ≤
      (∫ _ : Dir n, A ∂σ n)+(∫ ω, |E ω| ∂σ n) := by
    have h₁ := (hf j).1.add he
    have h₂ := ((hf j).1.integrable (by norm_num)).abs
    refine ⟨h₁,le_trans ?_ (add_le_add_right (hf j).2 _)⟩
    rw [←integral_add h₂ hiE.abs]
    exact integral_mono (h₁.integrable (by norm_num)).abs (h₂.add hiE.abs)
      (fun ω => abs_add_le _ _)
  refine budget hn hk hi hs hh hS hH hd hx hZ (Eventually.of_forall hf') ?_
    (Eventually.of_forall (fun j => violation_integrable (hs j) (hz j) (hf' j).1 _ _)) ?_ hv
  · filter_upwards with j
    filter_upwards [cut_cap (hs j) (hz j) (hh j),he₀] with ω hj h₀
    exact hj.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right h₀) (hd j).le) _)
  have hl := (cut_power hn hk hi hs hz hh hw hS hH hd ht ha hc hb hp).div_const (n:ℝ)
  rw [zero_div] at hl
  have h₁ : Tendsto (fun j => defect K (S j) (cut (S j) (d j) D) (d j)
      (field (S j) D)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) hl
    rw [Real.norm_eq_abs]
    exact defect_bound hn hk hi (hs j) (hz j) (hh j) (hw j) _ (hf j).1
  have h₂ := h₁.add_const (∫ ω, power K ω*E ω ∂σ n)
  rw [zero_add] at h₂
  refine h₂.congr' (Eventually.of_forall fun j => ?_)
  simp only [defect,Pi.add_apply,mul_add]
  rw [integral_add (QC.rate_int hk hi (hf j).1) (QC.rate_int hk hi he)]
  ring

end Planar.IAC
