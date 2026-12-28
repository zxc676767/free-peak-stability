import JNRows

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JN
open HD BP
variable {n j p q x y u z : ℕ} {a b c m d t : ℝ}

theorem low_error {l b : ℕ} (hn : 0 < n) (ha : a ∈ Icc (point l) (point b))
    (h₁ : n*x*D + b*z ≤ u*D + u*z + n*E*D)
    (h₂ : u*D + u*z ≤ n*x*D + l*z + n*E*D) :
    |(point u-(a-point u)*point z)/n - point x| ≤ point E := by
  have hd := posD
  have hr : 0 < (n:ℝ) := by positivity
  have hp := pt_nn z
  have hv : (n:ℝ)*x*D + b*(z:ℝ) ≤ u*(D:ℝ) + u*(z:ℝ) + n*(E:ℝ)*D := by exact_mod_cast h₁
  have hw : u*(D:ℝ) + u*(z:ℝ) ≤ n*(x:ℝ)*D + l*(z:ℝ) + n*(E:ℝ)*D := by exact_mod_cast h₂
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hr,sub_le_iff_le_add,div_le_iff₀ hr]
  have hl := mul_le_mul_of_nonneg_right ha.1 hp
  have hu := mul_le_mul_of_nonneg_right ha.2 hp
  constructor
  · apply le_trans _ (show point u-(point b-point u)*point z ≤ _ by linarith only [hu])
    unfold point
    apply le_of_mul_le_mul_left _ (pow_pos hd 2)
    linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) hv
  · apply le_trans (show _ ≤ point u-(point l-point u)*point z by linarith only [hl])
    unfold point
    apply le_of_mul_le_mul_left _ (pow_pos hd 2)
    linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) hw

theorem high_error {g h : ℕ} (hn : 0 < n) (hc : c ∈ Icc (point g) (point h))
    (h₁ : n*y*D + u*h ≤ n*D*D + u*z + n*E*D)
    (h₂ : n*D*D + u*z ≤ n*y*D + u*g + n*E*D) :
    |((n:ℝ)-point u*(c-point z))/n - point y| ≤ point E := by
  have hd := posD
  have hr : 0 < (n:ℝ) := by positivity
  have hp := pt_nn u
  have hv : (n:ℝ)*y*D + u*(h:ℝ) ≤ n*(D:ℝ)*D + u*(z:ℝ) + n*(E:ℝ)*D := by exact_mod_cast h₁
  have hw : n*(D:ℝ)*D + u*(z:ℝ) ≤ n*(y:ℝ)*D + u*(g:ℝ) + n*(E:ℝ)*D := by exact_mod_cast h₂
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hr,sub_le_iff_le_add,div_le_iff₀ hr]
  have hl := mul_le_mul_of_nonneg_left hc.1 hp
  have hu := mul_le_mul_of_nonneg_left hc.2 hp
  constructor
  · apply le_trans _ (show (n:ℝ)-point u*(point h-point z) ≤ _ by linarith only [hu])
    unfold point
    apply le_of_mul_le_mul_left _ (pow_pos hd 2)
    linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) hv
  · apply le_trans (show _ ≤ (n:ℝ)-point u*(point g-point z) by linarith only [hl])
    unfold point
    apply le_of_mul_le_mul_left _ (pow_pos hd 2)
    linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) hw

end Planar.JN
