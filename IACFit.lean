import IACNear
import IACPower
import IACDefect
import IACResult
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

theorem cut_fit [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hz : ∀ j, 0∈interior (S j)) (hS : Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hx : x∈K) (hZ : Tendsto Z atTop (𝓝 x))
    (ha : 0<A) (hsmall : ∀ j, d j*A<1/2)
    (hc : Continuous D) (hb : ∀ j, ∀ p∈bodyPolar (S j), |D p|≤A)
    (hv : Tendsto (fun j => ∫ ω, violation (S j) (Z j) (d j) (field (S j) D) ω ∂σ n)
      atTop (𝓝 0)) :
    Tendsto (fun j => volume.real
      (adjoin (cut (S j) (d j) D) (Z j) \ cut (S j) (d j) D)/d j) atTop (𝓝 0) := by
  choose hh hw hp using fun j => realize (hs j) (hz j) (hd j) ha (hsmall j) hc (hb j)
  have hH := cut_near hk hs hz hS hd ht ha hsmall hb
  have hf := fun j => field_integrable (hs j) (hz j) hc (hb j)
  refine adjoin_limit hn hk hi hs hh hS hH hd hx hZ (Eventually.of_forall hf)
    (Eventually.of_forall (fun j => cut_cap (hs j) (hz j) (hh j)))
    (Eventually.of_forall (fun j => violation_integrable (hs j) (hz j) (hf j).1 _ _)) ?_ hv
  have hl := (cut_power hn hk hi hs hz hh hw hS hH hd ht ha hc hb hp).div_const (n:ℝ)
  rw [zero_div] at hl
  refine squeeze_zero_norm (fun j => ?_) hl
  rw [Real.norm_eq_abs]
  exact defect_bound hn hk hi (hs j) (hz j) (hh j) (hw j) _ (hf j).1

end Planar.IAC
