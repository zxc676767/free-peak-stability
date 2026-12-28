import PEResult
import PEBand
import PABound
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PE
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {s u v y : ℝ} {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap}
  {o b₀ : ℕ → Space 2} {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}

open PA
variable {a : ℕ → Dual 2 → Space 2 → ℝ} {V : Dual 2 → Space 2 → ℝ}
    {l₀ δ c : ℝ} {x₀ : Space 2}

private theorem sign_factor {k t h : ℝ} (hd : 0 < δ) (hq : 0 < t+c) :
    (1+δ*((k-1)/δ+k*((h-c)/δ)/(t+c)))*(t+c) = k*(t- -h) := by
  field_simp
  ring

theorem comparison_control (h : Roots 2 s u v)
    (hg : closeTo K G) (ha : Sweep a V)
    (hd : ∀ j, 0 < OD.rate s F j) (ht : Tendsto (OD.rate s F) atTop (𝓝 0))
    {X : ℕ → ℝ} {r : ℝ} (hX : Tendsto X atTop (𝓝 1))
    (hl : Tendsto (levelSlope (OD.rate s F) X) atTop (𝓝 l₀))
    (hd' : Tendsto (levelBias s u v F r X) atTop (𝓝 r))
    (hx : Tendsto (foot s u v F o b₀ z) atTop (𝓝 x₀)) (m : ℕ → planeMap) (ξ : Space 2) :
    let P := apex s u v F m b₀ (fun _ => ξ)
    let D := shape s u v F m (foot s u v F o b₀ z) G a
    let l := levelSlope (OD.rate s F) X
    let d := levelBias s u v F r X
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ B ≥ C, 0 ≤ offsetF s u v (F j) →
      ∀ g, Matches s u v F P D l d r j g → ∀ y : ℝ, 0 < y → y ≠ -clockShift s u v F r j →
        ∃ H, HI.slice g (M (F j)) y = undo s u v (F j) (m j) (o j) (b₀ j) z y H ∧
          Band (G j) (width (OD.rate s F j) B (T s y+offsetF s u v (F j))) H := by
  intro P D l d
  obtain ⟨C,hC,hu⟩ := fit_control hg ha hd ht hl hd' hx ξ
  obtain ⟨A,_,hv⟩ := scalar_control hl hd'
  refine ⟨max C A,lt_max_of_lt_left hC,?_⟩
  filter_upwards [hu,hv,hX.eventually_const_lt zero_lt_one] with j hu' hv' hj
  intro B hB hc g hmatch y hy hy'
  let τ := clockShift s u v F r j
  let q := T s y+offsetF s u v (F j)
  let α := l j + d j/q
  have hk : 0 < ratioAt X j := Real.sqrt_pos.mpr (one_div_pos.mpr hj)
  have hq : 0 < q := add_pos_of_pos_of_nonneg (T_pos s hy) hc
  have hj' := hd j
  have he : (1+OD.rate s F j*α)*q = ratioAt X j*(T s y-T s (-τ)) := by
    rw [JGTV.reflect]
    exact sign_factor (k:=ratioAt X j) (h:=T (-s) τ) (t:=T s y)
      (c:=offsetF s u v (F j)) hj' hq
  rcases lt_or_gt_of_ne hy' with hneg|hpos
  · have h₁ := mul_neg_of_pos_of_neg hk (sub_neg.mpr (T_strict s hneg))
    rw [← he] at h₁
    have h₂ : 1+OD.rate s F j*α < 0 := neg_of_mul_neg_left h₁ hq.le
    have h₃ : 1 ≤ width (OD.rate s F j) B q := by
      have h₄ : |α| ≤ B*(1+q⁻¹) := hv' B ((le_max_right _ _).trans hB) q hq
      have hn : 1 < -(OD.rate s F j*α) := lt_neg_iff_add_neg.mpr h₂
      rw [← mul_neg] at hn
      exact hn.le.trans (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h₄) hj'.le)
    refine ⟨∅,?_,band_empty h₃⟩
    rw [hmatch.2.2.2.2 y hneg]
    simp [undo]
  have h₁ := mul_pos hk (sub_pos.mpr (T_strict s hpos))
  rw [← he] at h₁
  have h₂ : 0 < 1+OD.rate s F j*α := pos_of_mul_pos_left h₁ hq.le
  refine ⟨fitLevel s u v F o b₀ z G a l d (fun _ => ξ) (fun _ => y) j,?_,?_⟩
  · rw [hmatch.2.2.2.1 y hpos]
    exact (one_apex h G a l d (fun _ => ξ) m o b₀ z (fun _ => y) j hc hy).symm
  have h₃ := hu' B ((le_max_left _ _).trans hB) q hq h₂
  simpa only [fitLevel,imageLevel,translation,dilation,q,l,d] using h₃

theorem majorant (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j))
    {a : ℕ → Dual 2 → Space 2 → ℝ} {V₁ : Dual 2 → Space 2 → ℝ} (ha : Sweep a V₁)
    {x : Space 2} (hx : Tendsto (foot s u v F o b₀ z) atTop (𝓝 x))
    {X : ℕ → ℝ} {r l₀ : ℝ} (hX : Tendsto X atTop (𝓝 1))
    (hl₀ : Tendsto (levelSlope (OD.rate s F) X) atTop (𝓝 l₀))
    (hd' : Tendsto (levelBias s u v F r X) atTop (𝓝 r)) (ξ : Space 2) :
    let G := fun j => reference hk hz (hc j)
    let P := apex s u v F m b₀ (fun _ => ξ)
    let D := shape s u v F m (foot s u v F o b₀ z) G a
    let l := levelSlope (OD.rate s F) X
    let d := levelBias s u v F r X
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ g, Matches s u v F P D l d r j g →
      ∀ y : ℝ, 0 < y → y ≠ -clockShift s u v F r j →
        M (F j) / OD.rate s F j *
          HG.delta (family s u v (level (F j) u) (level (F j) v) y) (HI.slice g (M (F j)) y)
          ≤ C * (1+T s y)^2 := by
  intro G P D l d
  have hd : ∀ j, 0 < OD.rate s F j := hl.2.2.2.2.1
  have h₀ := ((error_limit 2 s).comp hl.1).sqrt
  rw [Real.sqrt_zero] at h₀
  have ht : Tendsto (OD.rate s F) atTop (𝓝 0) := h₀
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

end Planar.PE
