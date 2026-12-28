import ORTheta
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}

open OP
variable [Nontrivial (Space n)]

theorem weight_upper (hk : PR.Solid K) (hz : 0∈interior K)
    (hu : ∀ j, PR.Solid (U j)) (hv : ∀ j, PR.Solid (V j))
    (h₁ : ∀ j, 0∈interior (U j)) (h₂ : ∀ j, 0∈interior (V j))
    (hU : Near K U) (hV : Near K V) (he : 0<ε) :
    ∀ᶠ j in atTop, ∀ᵐ ω : Dir n ∂σ n, weight (U j) (V j) ω.1 ≤ 1+ε := by
  obtain ⟨_,M,hM,_,hm⟩ := hV.normals hk hv hz
  have ht := (show Tendsto (fun j => hausdorffDist K (U j)) atTop (𝓝 0) from hU).add hV
  have hl := ht.const_mul M
  rw [add_zero,mul_zero] at hl
  filter_upwards [hl.eventually_lt_const he,hm] with j hj hm'
  filter_upwards [sphere_touch (hv j) (h₂ j),hm'] with ω hω hh
  let q := nu (V j) 0 ω
  have h : weight (U j) (V j) ω.1 ≤ supVal (U j) q := by
    have ha := ray_le (hu j) (h₁ j) hω.nz (nu (V j) 0 ω)
    rw [hω.eq,reach,inv_mul_eq_div] at ha
    exact ha
  have hv' : supVal (V j) q=1 := hω.support
  have hq := abs_le.mp (support_near hk (hu j) q)
  have hq' := abs_le.mp (support_near hk (hv j) q)
  have hh' := mul_le_mul_of_nonneg_right
    (show ‖q‖≤M from hh) (add_nonneg
      (show 0≤hausdorffDist K (U j) from hausdorffDist_nonneg)
      (show 0≤hausdorffDist K (V j) from hausdorffDist_nonneg))
  linarith only [hq.1,hq'.2,h,hv',hh',hj]

omit [Nontrivial (Space n)] in
theorem weight_lower {e : ℝ} (he : 0<e) (ht : 0<t) (hu : 0<u) (h : t/u≤1+e) :
    1-e≤u/t := by
  have hx := (div_le_iff₀ hu).mp h
  apply (le_div_iff₀ ht).mpr
  rcases le_total t u with h'|h'
  · linarith only [h',mul_nonneg he.le ht.le]
  linarith only [hx,mul_le_mul_of_nonneg_left h' he.le]

end Planar.OR
