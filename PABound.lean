import PAFit
import PAScalar

noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PA
open Dimension NP NJ KY LD LY OD
open JS LU JGTV ND Ref LK LP NA
variable {K : Profile₂} {G : ℕ → Profile₂}
  {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}
  {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}
  {A B : Set (Space 2)} {ε δ q C : ℝ}


theorem majorant (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j))
    {a : ℕ → Dual 2 → ℝ} {V₁ : Dual 2 → ℝ} (ha : Sweep a V₁)
    {x : Space 2} (hx : Tendsto (foot s u v F o b₀ z) atTop (𝓝 x))
    {X : ℕ → ℝ} {r l₀ : ℝ} (hX : Tendsto X atTop (𝓝 1))
    (hl₀ : Tendsto (levelSlope (rate s F) X) atTop (𝓝 l₀))
    (hd' : Tendsto (levelBias s u v F r X) atTop (𝓝 r)) (ξ : Space 2) :
    let G := fun j => reference hk hz (hc j)
    let P := apex s u v F m b₀ (fun _ => ξ)
    let D := shape s u v F m (foot s u v F o b₀ z) G a
    let l := levelSlope (rate s F) X
    let d := levelBias s u v F r X
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ g, Matches s u v F P D l d r j g →
      ∀ y : ℝ, 0 < y → y ≠ -clockShift s u v F r j →
        M (F j) / rate s F j *
          HG.delta (family s u v (level (F j) u) (level (F j) v) y) (HI.slice g (M (F j)) y)
          ≤ C * (1+T s y)^2 := by
  intro G P D l d
  have hd : ∀ j, 0 < rate s F j := hl.2.2.2.2.1
  have h₀ := ((error_limit 2 s).comp hl.1).sqrt
  rw [Real.sqrt_zero] at h₀
  have ht : Tendsto (rate s F) atTop (𝓝 0) := h₀
  have hg : closeTo (prof hk hz) G := reference_close hk hz hc hl.2.2.2.2.2.2.2.1
  obtain ⟨C,hC,hu⟩ := raw_control hs h hl hk hz hc
  obtain ⟨B,_,hv⟩ := comparison_control h hg ha hd ht hX hl₀ hd' hx m ξ
  let R := max C B
  have hR : 0 < R := lt_max_of_lt_left hC
  have hm := OQ.Near.mass (U:=fun j => (G j).body) hg
    (solid (prof hk hz)) (fun j => solid (G j))
  have hh := (((slope_limit (by decide) hs h).comp hl.1).pow 2).mul hm
  let L := (JS.target 2 s)^2 * volume.real (prof hk hz).body + 1
  have hL : 0 < L := by unfold L; positivity
  have hoff := (offset_limit (by decide) hs h).comp hl.1
  refine ⟨32*L*R*(1+R),by positivity,?_⟩
  filter_upwards [hu,hv,ht.eventually_lt_const zero_lt_one,
    hl.1.eventually (near_data 2 s),hl.1.eventually (near_cross (by decide) hs h),
    hh.eventually_lt_const (lt_add_one _),hoff.eventually_lt_const zero_lt_one]
    with j hu' hv' hr hf hk' hm' hoff'
  intro g hmatch y hy hy'
  have hc' := hk'.2.1
  have hq := add_pos_of_pos_of_nonneg (T_pos s hy) hc'
  have hp : 0 < factor s u v (F j) y := mul_pos (scale_pos hf.1 hk'.1) hq
  obtain ⟨H,hH,hb⟩ := hv' R (le_max_right _ _) hc' g hmatch y hy hy'
  have harea := band_area (hl.2.1 j) (o j) (b₀ j) z hp
    (width_nn (hd j) hR hq) (hu' R (le_max_left _ _) y hy) hb
  rw [recovered hf.1 hk'.1 hc' _ _ _ hy,← hH] at harea
  have hscale : M (F j)*(JGTV.scale s u v (F j))^2*volume.real (G j).body ≤ L := by
    rw [scale_pow hf.1 (by decide)]
    exact hm'.le
  have hq' : T s y + offsetF s u v (F j) ≤ 1+T s y :=
    (add_le_add_left hoff'.le (T s y)).trans_eq (add_comm _ _)
  exact price_area hf.1.M_eq.1 measureReal_nonneg (hd j) hr.le hR hq hq'
    (T_pos s hy) hscale rfl harea

end Planar.PA
