import KMRay

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

def feeUp (A : ℝ → ℝ) (γ t : ℝ) := pdf 2 t * charge (t/γ * A t)

theorem up_int {A : ℝ → ℝ} (ha : Measurable A) (hb : ∀ t, |A t| ≤ B) (hg : 0 < γ) :
    Integrable (feeUp A γ) pos := by
  have hi : Integrable (pdf 3) pos := pdf_int 3
  have hm : Measurable (feeUp A γ) := by unfold feeUp pdf charge; fun_prop
  refine (hi.mul_const (6*B/γ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  have ht' : 0 < t := ht
  have hj := pdf_nn 2 ht'.le
  rw [feeUp,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hj (charge_nn _))]
  refine (mul_le_mul_of_nonneg_left (charge_le _) hj).trans ?_
  rw [abs_mul,abs_of_pos (show 0 < t/γ by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hb _) (show 0 ≤ t/γ by positivity))
      (by norm_num : (0:ℝ) ≤ 2)) hj).trans_eq ?_
  norm_num [pdf,Nat.factorial]
  ring

def Regular (β : ℝ) := ∀ d l, β*d ≤ excess bias d l

theorem upper_prices : Regular X ∧ Regular Y ∧ Regular Z1 :=
  ⟨face_prices.1,face_prices.2.1,face_prices.2.2.1⟩

theorem up_cut {A : ℝ → ℝ} (ha : Measurable A) (hb : ∀ t, |A t| ≤ 2*L)
    (hL : 0 ≤ L) (hg : 0 < γ) (hD : 0 < D) (hd : |d| ≤ B)
    (hp : Regular β) {l : ℝ} (hl : |l| ≤ L/γ)
    (he : ∀ t > 0, D*γ < t → t/γ*A t = d-t*l) :
    β*d ≤ (∫ t, feeUp A γ t ∂pos) + penalty B D L γ := by
  have hj : Integrable (pdf 1) pos := pdf_int 1
  have hw : (∫ t, penalty B D L γ * pdf 1 t ∂pos) = penalty B D L γ := by
    rw [integral_const_mul,pos,pdf_mass,mul_one]
  obtain ⟨hi,hv⟩ := weighted_price d l
  have hk := up_int ha hb hg
  refine (hp d l).trans ?_
  rw [← hv,← hw,← integral_add hk (hj.const_mul _)]
  refine integral_mono_ae hi (hk.add (hj.const_mul _)) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht'
  have ht : 0 < t := ht'
  dsimp only [feeUp]
  rcases lt_or_ge (D*γ) t with h|h
  · rw [he t ht h]
    have hB := (abs_nonneg _).trans hd
    exact le_add_of_nonneg_right (mul_nonneg (by unfold penalty;positivity) (pdf_nn _ ht.le))
  have hq := small_cut (r:=1) (u:=l) hL hg hD hd ht (by simpa using hl) (by simpa using h)
  norm_num [R] at hq
  have hv' := mul_nonneg (pdf_nn 2 ht.le) (charge_nn (d-t*l))
  exact (le_trans (by linarith only [hv'] : pdf 2 t * charge (d-t*l) ≤ 2*(pdf 2 t * charge (d-t*l))) hq).trans
    (le_add_of_nonneg_left (mul_nonneg (pdf_nn 2 ht.le) (charge_nn _)))
end Planar.JW.Patch
