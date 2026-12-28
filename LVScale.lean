import LVTaylor

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}

open LJ
variable {S : Base n} {K : ℝ≥0} {F : Space n → Space n}
  {u w : Space n} {R D P : ℝ}

variable {φ : Space n → ℝ} {G : Space n → Space n →L[ℝ] ℝ}
    {L : ℝ≥0} {M : ℝ}


variable {δ E : ℝ}

def scaled (X : Space n → Space n) (w : Space n) (δ : ℝ) (x : Space n) :=
  δ⁻¹ • disp X w x

theorem scaled_square {z a : ℝ} (hδ : 0 < δ) (hz : z ≤ a*(volume.real C - 1))
    (ha : 0 ≤ a) (he : volume.real C - 1 ≤ D*δ^2) : (δ⁻¹)^2*z ≤ a*D := by
  refine (mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left he ha))
    (sq_nonneg _)).trans_eq ?_
  field_simp;ring

theorem Transport.scaled_bound (h : Transport A C X Y) (hδ : 0 < δ)
    (he : volume.real C - 1 ≤ D*δ^2) (hE : 0 ≤ E)
    (hs : (∫ x in C, ‖disp X w x‖^2) ≤ E*(volume.real C-1)) :
    Continuous (scaled X w δ) ∧
    IntegrableOn (fun x => ‖scaled X w δ x‖^2) C ∧
    (∫ x in C, ‖scaled X w δ x‖^2) ≤ E*D ∧
    IntegrableOn (fun x => ‖fderiv ℝ (scaled X w δ) x‖^2) C ∧
    (∫ x in C, ‖fderiv ℝ (scaled X w δ) x‖^2) ≤ 2*D := by
  have hc : Continuous (scaled X w δ) := continuous_const.smul (h.lip w).continuous
  have ha : (fun x => ‖fderiv ℝ (scaled X w δ) x‖^2) =ᵐ[volume.restrict C]
      (fun x => (δ⁻¹)^2 * (gap X x)^2) := by
    filter_upwards [ae_restrict_of_ae (s:=C) ((h.lip w).ae_differentiableAt (μ:=volume)),
      ae_restrict_of_ae (s:=C) (h.derivative w)] with x hx hx'
    unfold scaled
    rw [fderiv_const_smul hx]
    erw [norm_smul (δ⁻¹ : ℝ) (fderiv ℝ (disp X w) x),Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),
      mul_pow,hx']
  have hd : IntegrableOn (fun x => (δ⁻¹)^2 * (gap X x)^2) C :=
    h.square.1.integrable.const_mul _
  refine ⟨hc,(hc.norm.pow 2).continuousOn.integrableOn_compact h.c.compact,?_,
    hd.congr_fun_ae ha.symm,?_⟩
  · simp only [scaled,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),
      mul_pow,integral_const_mul]
    exact scaled_square hδ hs hE he
  rw [integral_congr_ae ha,integral_const_mul]
  exact scaled_square hδ h.square.2 (by norm_num) he

theorem Transport.scaled_test (h : Transport A C X Y) (hδ : 0 < δ)
    (he : volume.real C - 1 ≤ D*δ^2) (hE : 0 ≤ E)
    (hs : (∫ x in C, ‖disp X w x‖^2) ≤ E*(volume.real C-1))
    (hd : ∀ x, HasFDerivAt φ (G x) x) (hl : LipschitzWith L G) (hM : 0 ≤ M)
    (hp : ∀ x∈A, |φ (x-w)| ≤ M) :
    |((∫ x in A, φ (x-w)) - (∫ x in C, φ x))/δ -
      (∫ x in C, G x (scaled X w δ x))| ≤ (M+L*E)*D*δ := by
  simp only [scaled,map_smul,smul_eq_mul,integral_const_mul]
  rw [← div_eq_inv_mul]
  rw [← sub_div,abs_div,abs_of_pos hδ,div_le_iff₀ hδ]
  exact (h.test hs hd hl hp).trans
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))

end Planar.LV

