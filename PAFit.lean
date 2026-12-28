import PAImage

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


variable {a : ℕ → Dual 2 → ℝ} {V : Dual 2 → ℝ}
  {l₀ : ℝ} {x₀ : Space 2}

private theorem sign_factor {k t h : ℝ} (hd : 0 < δ) (hq : 0 < t+c) :
    (1+δ*((k-1)/δ+k*((h-c)/δ)/(t+c)))*(t+c) = k*(t- -h) := by
  field_simp
  ring

theorem comparison_control (h : Roots 2 s u v)
    (hg : closeTo K G) (ha : Sweep a V)
    (hd : ∀ j, 0 < rate s F j) (ht : Tendsto (rate s F) atTop (𝓝 0))
    {X : ℕ → ℝ} {r : ℝ} (hX : Tendsto X atTop (𝓝 1))
    (hl : Tendsto (levelSlope (rate s F) X) atTop (𝓝 l₀))
    (hd' : Tendsto (levelBias s u v F r X) atTop (𝓝 r))
    (hx : Tendsto (foot s u v F o b₀ z) atTop (𝓝 x₀)) (m : ℕ → planeMap) (ξ : Space 2) :
    let P := apex s u v F m b₀ (fun _ => ξ)
    let D := shape s u v F m (foot s u v F o b₀ z) G a
    let l := levelSlope (rate s F) X
    let d := levelBias s u v F r X
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ B ≥ C, 0 ≤ offsetF s u v (F j) →
      ∀ g, Matches s u v F P D l d r j g → ∀ y : ℝ, 0 < y → y ≠ -clockShift s u v F r j →
        ∃ H, HI.slice g (M (F j)) y = undo s u v (F j) (m j) (o j) (b₀ j) z y H ∧
          Band (G j) (width (rate s F j) B (T s y+offsetF s u v (F j))) H := by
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
  have he : (1+rate s F j*α)*q = ratioAt X j*(T s y-T s (-τ)) := by
    rw [JGTV.reflect]
    exact sign_factor (k:=ratioAt X j) (h:=T (-s) τ) (t:=T s y)
      (c:=offsetF s u v (F j)) hj' hq
  rcases lt_or_gt_of_ne hy' with hneg|hpos
  · have h₁ := mul_neg_of_pos_of_neg hk (sub_neg.mpr (T_strict s hneg))
    rw [← he] at h₁
    have h₂ : 1+rate s F j*α < 0 := neg_of_mul_neg_left h₁ hq.le
    have h₃ : 1 ≤ width (rate s F j) B q := by
      have h₄ : |α| ≤ B*(1+q⁻¹) := hv' B ((le_max_right _ _).trans hB) q hq
      have hn : 1 < -(rate s F j*α) := lt_neg_iff_add_neg.mpr h₂
      rw [← mul_neg] at hn
      exact hn.le.trans (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h₄) hj'.le)
    refine ⟨∅,?_,band_empty h₃⟩
    rw [hmatch.2.2.2.2 y hneg]
    simp [undo]
  have h₁ := mul_pos hk (sub_pos.mpr (T_strict s hpos))
  rw [← he] at h₁
  have h₂ : 0 < 1+rate s F j*α := pos_of_mul_pos_left h₁ hq.le
  refine ⟨fitLevel s u v F o b₀ z G a l d (fun _ => ξ) (fun _ => y) j,?_,?_⟩
  · rw [hmatch.2.2.2.1 y hpos]
    exact (one_apex h G a l d (fun _ => ξ) m o b₀ z (fun _ => y) j hc hy).symm
  have h₃ := hu' B ((le_max_left _ _).trans hB) q hq h₂
  simpa only [fitLevel,imageLevel,translation,dilation,q,l,d] using h₃

end Planar.PA
