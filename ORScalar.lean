import OQConclusion
import OPTransfer
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension NI ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}

theorem compare {α β c d l θ κ : ℝ}
    (hk : 0<κ) (hk' : κ≤t) (hk'' : κ≤1-t)
    (hθ : 0<θ) (_h₀ : 0≤a) (_h₁ : 0≤b) (hs : a+b=2)
    (hα : α≤a) (hβ : β≤b)
    (h₂ : θ*α≤c) (h₃ : θ*β≤d) (hw : (1-t)*c+t*d=1)
    (hl : l=2-α-β) (hz : θ≤(c+d)/2)
    (hu : 1≤θ*((1-t)*a+t*b)) (hc : 0≤c) (hd : 0≤d) :
    θ≤1/κ ∧ |(d-c)-θ*(b-a)| ≤ (1/κ^2+1/κ)*l := by
  have ht : 0<t := hk.trans_le hk'
  have ht' : 0<1-t := hk.trans_le hk''
  have hh : θ≤1/κ := (le_div_iff₀ hk).mpr (by
    linarith only [hw,mul_le_mul_of_nonneg_left hz hk.le,
      mul_le_mul_of_nonneg_left hk' hd,mul_le_mul_of_nonneg_left hk'' hc])
  refine ⟨hh,?_⟩
  have he : 0≤l := by linarith only [hs,hl,hα,hβ]
  have hh' : κ*((c-θ*α)+(d-θ*β)) ≤ θ*l := by
    have h₄ := mul_le_mul_of_nonneg_left
      (show (1-t)*(a-α)+t*(b-β)≤l by
        linarith only [hs,hl,mul_nonneg ht.le (sub_nonneg.mpr hα),
          mul_nonneg ht'.le (sub_nonneg.mpr hβ)]) hθ.le
    linarith only [h₄,hu,hw,mul_le_mul_of_nonneg_right hk' (sub_nonneg.mpr h₃),
      mul_le_mul_of_nonneg_right hk'' (sub_nonneg.mpr h₂)]
  have h₅ : (c-θ*α)+(d-θ*β) ≤ 1/κ^2*l := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (sq_pos_of_pos hk)]
    linarith only [mul_le_mul_of_nonneg_left hh' hk.le,
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hk).mp hh) he]
  have h₆ : θ*(a-α)+θ*(b-β) ≤ 1/κ*l := by
    have h₇ : l=(a-α)+(b-β) := by linarith only [hl,hs]
    exact (by rw [←mul_add,←h₇];exact mul_le_mul_of_nonneg_right hh he)
  rw [abs_le]
  constructor <;> linarith only [h₂,h₃,h₅,h₆,mul_le_mul_of_nonneg_left hα hθ.le,
    mul_le_mul_of_nonneg_left hβ hθ.le]

end Planar.OR
