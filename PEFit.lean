import PESpatial
import PEBody
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PE
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {s u v y : ℝ} {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap}
  {o b₀ : ℕ → Space 2} {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}

def fitLevel (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (o b₀ : ℕ → Space 2) (z : Space 2)
    (G : ℕ → Profile₂) (a : ℕ → Dual 2 → Space 2 → ℝ) (l d : ℕ → ℝ) (ξ : ℕ → Space 2) (Y : ℕ → ℝ) :=
  imageLevel G (OD.rate s F) (dilation s u v F Y l d)
    (translation s u v F Y l d (foot s u v F o b₀ z) ξ) a

theorem one_apex (h : Roots 2 s u v) (G : ℕ → Profile₂) (a : ℕ → Dual 2 → Space 2 → ℝ)
    (l d : ℕ → ℝ) (ξ : ℕ → Space 2) (m : ℕ → planeMap) (o b₀ : ℕ → Space 2)
    (z : Space 2) (Y : ℕ → ℝ) (j : ℕ)
    (hc : 0≤offsetF s u v (F j)) (hy : 0<Y j) :
    undo s u v (F j) (m j) (o j) (b₀ j) z (Y j) (fitLevel s u v F o b₀ z G a l d ξ Y j) =
      coneLayer (apex s u v F m b₀ ξ j) (shape s u v F m (foot s u v F o b₀ z) G a j)
        (radiusAt s u v F l d j (Y j)) := by
  let c := offsetF s u v (F j)
  let t := T s (Y j)+c
  let x := foot s u v F o b₀ z j
  let k := JGTV.scale s u v (F j)
  let r := dilation s u v F Y l d j
  let δ := OD.rate s F j
  let B := shiftAt s u v c
  have ht : 0<t := add_pos_of_pos_of_nonneg (T_pos s hy) hc
  have he : z+(2*weight s u v c (Y j)-1) • b₀ j-o j=(B/t) • b₀ j-x := by
    rw [split_weight h hy hc,add_smul]
    unfold B t x foot angle leanAt
    dsimp [c]
    abel
  simp only [undo,fitLevel,imageLevel,coneLayer,shape,image_image]
  apply congrArg (fun g : Space 2 → Space 2 => g '' slice (G j) (OD.rate s F j) (a j))
  funext w
  change (k*t) • (m j).symm ((1+δ*r) • w + δ • (t⁻¹ • ξ j-r • x) +
    (z+(2*weight s u v c (Y j)-1) • b₀ j)-o j) =
      k • (m j).symm (B • b₀ j+δ • ξ j)+((1+δ*l j)*t+δ*d j) • (k • (m j).symm (w-x))
  rw [add_sub_assoc,he,← add_sub_assoc]
  rw [mul_smul,← map_smul,coordinates ht B x (ξ j) (b₀ j) w (r:=r) (l:=l j) (d:=d j) rfl,
    map_add,map_smul,smul_add,smul_comm k]

def integrand (hk : PR.Solid X₀) (hz : z∈interior X₀) (s u v y : ℝ) (U : Dual 2 → ℝ) (V₁ : Dual 2 → Space 2 → ℝ)
    (l d : ℝ) (x ξ : Space 2) (ω : Dir 2) :=
  let p := nu X₀ z ω
  let r := l+d/T s y
  ((prof hk hz).r ω)^2 * |(2*weight s u v 0 y-1)*U p-
    (r*supVal (prof hk hz).body p+V₁ p ((prof hk hz).r ω • ω.1)+p ((T s y)⁻¹ • ξ-r • x))|

theorem fit_limit (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j))
    {a : ℕ → Dual 2 → Space 2 → ℝ} {V₁ : Dual 2 → Space 2 → ℝ} (ha : Sweep a V₁)
    {l d Y : ℕ → ℝ} {ξ : ℕ → Space 2} {l₀ d₀ : ℝ} {x ξ₀ : Space 2}
    (hx : Tendsto (foot s u v F o b₀ z) atTop (𝓝 x))
    (hl₀ : Tendsto l atTop (𝓝 l₀)) (hd₀ : Tendsto d atTop (𝓝 d₀))
    (hξ : Tendsto ξ atTop (𝓝 ξ₀)) (hy : 0<y) (hY : Tendsto Y atTop (𝓝 y)) :
    let G := fun j => reference hk hz (hc j)
    Tendsto (fun j => cost volume (positioned s u v (F j) (m j) (o j) (b₀ j) z (Y j))
      (fitLevel s u v F o b₀ z G a l d ξ Y j) / OD.rate s F j) atTop
      (𝓝 (∫ ω, integrand hk hz s u v y U V₁ l₀ d₀ x ξ₀ ω ∂σ 2)) := by
  intro G
  have ht := (((T_continuous s).tendsto y).comp hY).add ((offset_limit (by decide) hs h).comp hl.1)
  rw [add_zero] at ht
  have hr := hl₀.add (hd₀.div ht (T_pos s hy).ne')
  have hv := ((ht.inv₀ (T_pos s hy).ne').smul hξ).sub (hr.smul hx)
  exact common hs h hl hk hz hc hy hY ha hr hv

theorem physical (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j))
    {a : ℕ → Dual 2 → Space 2 → ℝ} {V₁ : Dual 2 → Space 2 → ℝ} (ha : Sweep a V₁)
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

end Planar.PE
