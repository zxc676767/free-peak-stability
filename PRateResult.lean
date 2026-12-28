import PRateCost
import PRateWeight
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PRate
open Dimension NP NJ Ref
variable {s c t : ℝ} {B L : ℝ → ℝ} {l : JD.Test PI.Z}

variable {w ξ : Dir 2 → ℝ}

theorem weighted (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L)
    (hc : c∈Ioo (-1:ℝ) 1) (l : JD.Test PI.Z)
    (hw : Integrable w (σ 2)) (hn : ∀ᵐ ω ∂σ 2, 0≤w ω)
    (hu : Uniform w ξ)
    (hm : (∫ ω, w ω ∂σ 2)*c/2 ≤
      ∫ ω, w ω*ξ ω*((1+2*s)/2*PK.moment s l ω) ∂σ 2) :
    (∫ ω, w ω*(-PK.α s l ω+c) ∂σ 2) ≤ (∫ ω, w ω ∂σ 2)*L (-c) := by
  have hs' : 0<1+2*s := by simpa using hs
  obtain ⟨t,ht,hb,he⟩ := tilted hs hq hc
  have h₁ := cost_continuous hs' t
  have h₂ := hu.integrable hw hn h₁
  have h₃ := hu.integrable hw hn (φ:=fun x => x) continuous_id
  have h₄ := PK.moment_int hs l h₃
  have h₅ := PK.alpha_int hs l hw
  have h₆ : Integrable (fun ω => w ω*(-PK.α s l ω+c)) (σ 2) := by
    refine (h₅.neg.add (hw.mul_const c)).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply,Pi.neg_apply]
    ring
  have h₇ : Integrable (fun ω => w ω*ξ ω*((1+2*s)/2*PK.moment s l ω)) (σ 2) := by
    refine (h₄.const_mul ((1+2*s)/2)).congr (Eventually.of_forall fun ω => ?_)
    ring
  have hd : (∫ ω, w ω*(-PK.α s l ω+c) ∂σ 2) ≤
      ∫ ω, w ω*cost s t (ξ ω)-(t*2)*(w ω*ξ ω*((1+2*s)/2*PK.moment s l ω))+w ω*c ∂σ 2 := by
    apply integral_mono_ae h₆ ((h₂.sub (h₇.const_mul _)).add (hw.mul_const c))
    filter_upwards [hn] with ω hω
    simp only [Pi.add_apply,Pi.sub_apply]
    linarith only [mul_le_mul_of_nonneg_left (hb l ω (ξ ω)) hω]
  rw [integral_add _ (hw.mul_const c),integral_sub h₂ (h₇.const_mul _),
    integral_mul_const,integral_const_mul,hu _ h₁,he] at hd
  · linarith only [hd,mul_le_mul_of_nonneg_left hm ht.le]
  exact h₂.sub (h₇.const_mul _)

end Planar.PRate