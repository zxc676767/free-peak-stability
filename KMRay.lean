import KMAverage

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

local instance : IsFiniteMeasure unit := by unfold unit; infer_instance
local instance : SFinite pos := by unfold pos; infer_instance

theorem const_int (x : ℝ) :
    Integrable (fun q : ℝ × ℝ => x*pdf 1 q.2) (unit.prod pos) ∧
    (∫ q : ℝ × ℝ, x*pdf 1 q.2 ∂unit.prod pos) = x := by
  have hi : Integrable (pdf 1) pos := pdf_int 1
  have h := (integrable_const (μ:=unit) x).mul_prod hi
  refine ⟨h,?_⟩
  rw [integral_prod _ h]
  simp [integral_const_mul,pos,pdf_mass,unit,Real.volume_real_Ioc]

def Price (β : ℝ) := ∀ d l, Ray l → β*d ≤ rayCost bias d l

theorem lower_prices : Price X ∧ Price Y0 ∧ Price Z0 := by
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := face_prices
  exact ⟨fun d l hl => (h₁ d l hl).trans_eq (total_cost hl _ _).symm,
    fun d l hl => (h₂ d l hl).trans_eq (total_cost hl _ _).symm,
    fun d l hl => (h₃ d l hl).trans_eq (total_cost hl _ _).symm⟩

theorem truncated {A : ℝ × ℝ → ℝ} (ha : Measurable A) (hb : ∀ q, |A q| ≤ 2*L)
    (hL : 0 ≤ L) (hg : 0 < γ) (hD : 0 < D) (hd : |d| ≤ B)
    (hp : Price β) {l : ℝ → ℝ} (hl : Ray l)
    (hs : ∀ r ∈ Ioc (0:ℝ) 1, |l r| ≤ r*(L/γ))
    (he : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t > 0, D*γ < r*t → r*t/γ*A (r,t) = d-t*l r) :
    β*d ≤ (∫ q, feeAt A γ q ∂unit.prod pos) + penalty B D L γ := by
  obtain ⟨hi,hv⟩ := total_charge hl d
  obtain ⟨hj,hw⟩ := const_int (penalty B D L γ)
  have hk := feeAt_int ha hb hg
  refine (hp d l hl).trans ?_
  rw [← hv,← hw,← integral_add hk hj]
  refine integral_mono_ae hi (hk.add hj) ?_
  filter_upwards [prod_domain] with q hq
  obtain ⟨hr,ht⟩ := hq
  change 0 < q.2 at ht
  have hr' := hr.1
  dsimp only [feeAt]
  rcases lt_or_ge (D*γ) (q.1*q.2) with h|h
  · rw [show q.1*q.2/γ * A q = d-q.2*l q.1 from he _ hr _ ht h]
    have hB := (abs_nonneg _).trans hd
    exact le_add_of_nonneg_right (mul_nonneg (by unfold penalty;positivity) (pdf_nn _ ht.le))
  exact (small_cut hL hg hD hd ht (hs _ hr) h).trans (le_add_of_nonneg_left
    (mul_nonneg (by unfold R;positivity) (mul_nonneg (pdf_nn 2 ht.le) (charge_nn _))))
end Planar.JW.Patch
