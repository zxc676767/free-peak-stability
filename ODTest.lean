import ODFitLimit
import ODArea
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

open JS LU JGTV ND Ref LK LP NA
variable {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}

variable {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}


def testCost (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (p : ℕ → Space 2)
    (D : ℕ → Set (Space 2)) (l d : ℕ → ℝ) (j : ℕ) (y : ℝ) :=
  cost volume (family s u v (level (F j) u) (level (F j) v) y)
    (coneLayer (p j) (D j) (radiusAt s u v F l d j y)) /
      ((factor s u v (F j) y)^2*rate s F j)

theorem physical (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j))
    {a : ℕ → Dual 2 → ℝ} {V₁ : Dual 2 → ℝ} (ha : Sweep a V₁)
    {l d Y : ℕ → ℝ} {ξ : ℕ → Space 2} {l₀ d₀ : ℝ} {x ξ₀ : Space 2}
    (hx : Tendsto (foot s u v F o b₀ z) atTop (𝓝 x))
    (hl₀ : Tendsto l atTop (𝓝 l₀)) (hd₀ : Tendsto d atTop (𝓝 d₀))
    (hξ : Tendsto ξ atTop (𝓝 ξ₀)) (hy : 0<y) (hY : Tendsto Y atTop (𝓝 y)) :
    let G := fun j => reference hk hz (hc j)
    let D := shape s u v F m (foot s u v F o b₀ z) G a
    Tendsto (fun j => testCost s u v F (apex s u v F m b₀ ξ) D l d j (Y j)) atTop
      (𝓝 (∫ ω, integrand hk hz s u v y U V₁ l₀ d₀ x ξ₀ ω ∂σ 2)) := by
  intro G D
  refine (fit_limit hs h hl hk hz hc ha hx hl₀ hd₀ hξ hy hY).congr' ?_
  filter_upwards [hl.1.eventually (near_data 2 s),hl.1.eventually (near_cross (by decide) hs h),
    hY.eventually_const_lt hy] with j hi hv hj
  have hp : 0<factor s u v (F j) (Y j) :=
    mul_pos (scale_pos hi.1 hv.1) (add_pos_of_pos_of_nonneg (T_pos s hj) hv.2.1)
  have hw := undo_cost (hl.2.1 j) (o j) (b₀ j) z hp
    (positioned s u v (F j) (m j) (o j) (b₀ j) z (Y j)) (fitLevel s u v F o b₀ z G a l d ξ Y j)
  rw [recovered hi.1 hv.1 hv.2.1 _ _ _ hj,one_apex h _ _ _ _ _ _ _ _ _ _ _ hv.2.1 hj] at hw
  unfold testCost D
  rw [hw,mul_div_mul_left _ _ (pow_pos hp 2).ne']

end Planar.OD
