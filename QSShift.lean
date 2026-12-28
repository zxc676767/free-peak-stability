import QSCap

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QS
variable {n : ℕ} {a b x y z t u p : ℝ}


variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X : Ω → ℝ} {Y : Ω' → ℝ}

theorem cap_int (hx : Measurable X) (p t u : ℝ) :
    Integrable (fun x => cap u (p*(X x-t))) μ := by
  have hm : Measurable (fun x => cap u (p*(X x-t))) := by unfold cap; fun_prop
  apply (integrable_const (u^2)).mono' hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (cap_bounds _ _).1]
  exact (cap_bounds _ _).2

theorem shift (hx : Measurable X) (hy : Measurable Y)
    (hx2 : Integrable (fun x => (X x)^2) μ) (hy2 : Integrable (fun y => (Y y)^2) ν)
    (ho : Center.ConvexOrder μ X ν Y) (hp : p^2 = 1) (hu : 0 ≤ u)
    {A : Set Ω} {B : Set Ω'} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hA : ∀ x ∉ A, p*(X x-t) ≤ 0) (hB : ∀ y ∈ B, u ≤ p*(Y y-t)) :
    ν.real B*u^2 ≤ μ.real A*u^2 + ((∫ y, (Y y)^2 ∂ν) - (∫ x, (X x)^2 ∂μ)) := by
  have hi := cap_int (μ:=μ) hx p t u
  have hj := cap_int (μ:=ν) hy p t u
  have h := ho _ (test_convex hp u t) (hx2.sub hi) (hy2.sub hj)
  rw [integral_sub hx2 hi,integral_sub hy2 hj] at h
  have h₁ : (∫ x, cap u (p*(X x-t)) ∂μ) ≤ μ.real A*u^2 := by
    rw [← smul_eq_mul,← integral_indicator_const _ ha]
    apply integral_mono hi ((integrable_const _).indicator ha)
    intro x
    dsimp only
    by_cases he : x ∈ A
    · rw [indicator_of_mem he]
      exact (cap_bounds _ _).2
    rw [indicator_of_not_mem he,cap_zero u (hA _ he)]
  have h₂ : ν.real B*u^2 ≤ (∫ y, cap u (p*(Y y-t)) ∂ν) := by
    rw [← smul_eq_mul,← integral_indicator_const _ hb]
    apply integral_mono ((integrable_const _).indicator hb) hj
    intro y
    dsimp only
    by_cases he : y ∈ B
    · rw [indicator_of_mem he,cap_full hu (hB _ he)]
    rw [indicator_of_not_mem he]
    exact (cap_bounds _ _).1
  linarith only [h,h₁,h₂]

end Planar.QS
