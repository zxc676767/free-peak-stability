import OTSharp
import OPRates
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OT
open Dimension ND BP Ref CX JS
variable {s u v y x : ℝ} {m n : ℕ}

open OP
variable {F : ℕ → Space (m+2) → ℝ} {E : ℝ} {β : ℕ → ℝ}


def radiusCost (m : ℕ) (x : ℝ) := 2*((m+1:ℕ):ℝ)*(1-x)/x^2

theorem exterior_left (h : Roots (m+2) s u v) (hy : 0<y) (hl : y<u) :
    target (m+2) s*T s y*radiusCost m (alpha s y v 0 u) =
      amplitude m s u v*sharpCap s u v y := by
  have h₁ := T_pos s hy
  have h₂ := T_pos s h.lo
  have h₃ := sub_pos.mpr (T_strict s h.hi)
  have h₄ := sub_pos.mpr (T_strict s (hl.trans h.hi))
  have hp := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (T_strict s hl).le)
    (sub_nonpos.mpr (T_strict s (hl.trans h.hi)).le)
  unfold radiusCost alpha bracket amplitude sharpCap
  rw [abs_of_nonneg hp]
  simp only [add_zero]
  field_simp
  ring

theorem exterior_right (h : Roots (m+2) s u v) (hr : v<y) :
    target (m+2) s*T s y*
      radiusCost m ((T s v-T s u)/(T s y-T s u)*T s y/T s v) =
      amplitude m s u v*sharpCap s u v y := by
  have h₁ := T_pos s (h.lo.trans (h.hi.trans hr))
  have h₂ := T_pos s (h.lo.trans h.hi)
  have h₃ := sub_pos.mpr (T_strict s h.hi)
  have h₄ := sub_pos.mpr (T_strict s (h.hi.trans hr))
  have hp := mul_nonneg (sub_nonneg.mpr (T_strict s (h.hi.trans hr)).le)
    (sub_nonneg.mpr (T_strict s hr).le)
  unfold radiusCost amplitude sharpCap
  rw [abs_of_nonneg hp]
  field_simp
  ring

def RadiusAt (s u v y x E : ℝ) (F : ℕ → Space (m+2) → ℝ) :=
  ∃ β : ℕ → ℝ,
    (∀ᶠ j in atTop, profile s (F j) y = secant s u v (F j) y*β j) ∧
    Lower (fun j => (1-β j)/(Real.sqrt (V.errorV s (F j)))^2) (radiusCost m x*E)

theorem from_radius (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s)) (hy : 0<y) (hr : RadiusAt s u v y x E F)
    (hx : target (m+2) s*T s y*radiusCost m x = amplitude m s u v*sharpCap s u v y) :
    Lower (fun j => OP.rate s u v (F j) y) (amplitude m s u v*sharpCap s u v y*E) := by
  have hn : 0<m+2 := by omega
  obtain ⟨β,hβ,hl⟩ := hr
  have hu := (slope_limit hn hs h).mul ((offset_limit hn hs h).const_add (T s y))
  rw [add_zero] at hu
  have ht : Tendsto (fun j => secant s u v (F j) y) atTop (𝓝 (target (m+2) s*T s y)) :=
    hu.comp hf
  have hw := hl.scale ht (mul_pos (target_pos hs) (T_pos s hy))
  rw [←mul_assoc,hx] at hw
  refine hw.raise ?_
  filter_upwards [hβ,hf.eventually (near_data _ _)] with j hj he
  rw [Real.sq_sqrt he.2.le,OP.rate,hj,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ he.2.le
  rw [show secant s u v (F j) y*(1-β j)=
    -(secant s u v (F j) y*β j-secant s u v (F j) y) by ring]
  exact neg_le_abs _

end Planar.OT