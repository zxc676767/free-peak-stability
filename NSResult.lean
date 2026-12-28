import NSApprox
import NCResult
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NS
open Dimension ND Ref JS NA NL NC
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}
variable {K : ℝ → Set (Space n)} {U : ℕ → ℝ → Set (Space n)}

theorem lift_two (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    {η : ℝ} (hη : 0<η) :
    ∃ r>0, ∀ ε>0, normalized (two n s u v) ε ≤ normalized (polyMod n s) (r*ε) + η := by
  obtain ⟨L,hL,hl⟩ := LU.global_modulus hn hs
  let r := 1+η/L
  have hr : 1<r := lt_add_of_pos_right _ (div_pos hη hL)
  have hr' := zero_lt_one.trans hr
  refine ⟨r,hr',?_⟩
  intro ε hε
  have hp := mul_pos hr' hε
  have he := compare_two hn hs h hε.le (lt_mul_of_one_lt_left hε hr)
  have hd := poly_bounds hn hs h hp.le
  let y := normalized (polyMod n s) (r*ε)
  have hy : 0 ≤ y := div_nonneg hd.1 (Real.sqrt_nonneg _)
  have hy' : y ≤ L := (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mpr (hd.2.1.trans (hl _ hp.le))
  have eq : polyMod n s (r*ε) = y * (Real.sqrt r * Real.sqrt ε) := by
    rw [←Real.sqrt_mul hr'.le]
    exact (div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne').symm
  have hu : Real.sqrt r ≤ r := (Real.sqrt_le_iff).mpr ⟨hr'.le,by nlinarith⟩
  have h₁ : y*Real.sqrt r ≤ y+η := by
    apply le_trans (mul_le_mul_of_nonneg_left hu hy)
    unfold r
    linarith only [mul_le_mul_of_nonneg_right hy' (div_pos hη hL).le,
      mul_div_cancel₀ η hL.ne']
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hε)).mpr (he.trans (by
    rw [eq,←mul_assoc];exact mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _)))

theorem finite_comparison (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    Comparison (normalized (FP.modulus n s)) (normalized (polyMod n s)) := by
  obtain ⟨u,v,h⟩ := roots_exist hn hs
  constructor
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_le_div_of_nonneg_right (poly_bounds hn hs h (show 0<ε from hε).le).2.1
      (Real.sqrt_nonneg _)
  intro η hη
  obtain ⟨r,hr,he⟩ := (normalized_compare hn hs h).upper _ (half_pos hη)
  obtain ⟨a,ha,hu⟩ := lift_two hn hs h (half_pos hη)
  refine ⟨a*r,mul_pos ha hr,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with ε hε hp
  rw [mul_assoc]
  linarith only [hε,hu _ (mul_pos hr (show 0<ε from hp))]

theorem finite_endpoints (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (c : ℝ) :
    let F := normalized (FP.modulus n s)
    let G := normalized (polyMod n s)
    (Above F c ↔ Above G c) ∧ (Below F c ↔ Below G c) ∧
    (Tendsto F (𝓝[>] (0:ℝ)) (𝓝 c) ↔ Tendsto G (𝓝[>] (0:ℝ)) (𝓝 c)) := by
  have H := finite_comparison hn hs
  exact ⟨H.above c,H.below c,H.limit_iff c⟩
end Planar.NS
