import XTSharp

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.XT
open Ref
variable {n : ℕ} {s t m B y z : ℝ} {e : ℕ → ℝ → ℝ}

/-- Scheffé's lemma with only a pointwise asymptotic lower bound. -/
theorem convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : ℕ → Ω → ℝ}
    {G : Ω → ℝ} (hi : ∀ᶠ j in atTop, Integrable (F j) μ)
    (hp : ∀ᶠ j in atTop, ∀ᵐ y ∂μ, 0≤F j y) (hg : Integrable G μ)
    (hg' : ∀ᵐ y ∂μ, 0≤G y)
    (h : ∀ᵐ y ∂μ, ∀ r : ℝ, r<G y → ∀ᶠ j in atTop, r≤F j y)
    (he : Tendsto (fun j => ∫ y, F j y ∂μ) atTop (𝓝 (∫ y, G y ∂μ))) :
    Tendsto (fun j => ∫ y, |F j y-G y| ∂μ) atTop (𝓝 0) := by
  let U := fun j y => min (F j y) (G y)
  have hi' : ∀ᶠ j in atTop, Integrable (U j) μ := hi.mono fun _ hj => hj.inf hg
  have hp' : ∀ᶠ j in atTop, ∀ᵐ y ∂μ, 0≤U j y := by
    filter_upwards [hp] with j hj
    filter_upwards [hj,hg'] with y hy hy'
    exact le_min hy hy'
  have hh : ∀ᵐ y ∂μ, ∀ r : ℝ, r<G y → ∀ᶠ j in atTop, r≤U j y := by
    filter_upwards [h] with y hy
    intro r hr
    filter_upwards [hy r hr] with j hj
    exact le_min hj hr.le
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let A := ∫ y, G y ∂μ
  filter_upwards [hi,hi',fatou hi' hp' hg hh (A-ε/4) (sub_lt_self _ (by positivity)),
    he.eventually_lt_const (show A<A+ε/2 from lt_add_of_pos_right _ (by positivity))]
    with j hj hu h₁ h₂
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hm : (∫ y, |F j y-G y| ∂μ) = (∫ y, F j y ∂μ)+A-2*(∫ y, U j y ∂μ) := by
    unfold A
    have hJ : Integrable (fun y => F j y + G y) μ := hj.add hg
    rw [←integral_add hj hg,←integral_const_mul,←integral_sub hJ (hu.const_mul 2)]
    apply integral_congr_ae
    filter_upwards with y
    simp only [U]
    rcases le_total (F j y) (G y) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]
    ring
  rw [hm]
  linarith only [h₁,h₂]

theorem pair_convergence (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hi : ∀ᶠ j in atTop, IntegrableOn (e j) (Ioi 0))
    (hp : ∀ᶠ j in atTop, ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0≤e j y)
    (h : ∀ y z : ℝ, 0<y → y<z → ∀ r : ℝ, r<B*((T s y)⁻¹-(T s z)⁻¹) →
      ∀ᶠ j in atTop, r≤e j y/(Real.exp (-y)*T s y^n)+e j z/(Real.exp (-z)*T s z^n))
    (hB : 0≤B) (he : Tendsto (fun j => ∫ y in Ioi 0, e j y) atTop (𝓝 (B*spread n s))) :
    Tendsto (fun j => ∫ p, |pair (w n s) (e j) p - pair (w n s) (optimum n s B) p|
      ∂halves (cut n s)) atTop (𝓝 0) := by
  obtain ⟨ht,hl,hr⟩ := cut_spec hs
  have hw : ∀ y : ℝ, 0<y → 0<w n s y := fun _ hy => w_pos n s hy
  have ho := opt_int hn hs B
  have hp' : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0≤optimum n s B y :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hy => opt_nonneg n s hB hy
  have hu := pair_int ht (w_int hs) hl hr ho
  refine convergence (hi.mono fun _ hj => (pair_int ht (w_int hs) hl hr hj).1)
    (hp.mono fun _ hj => pair_nn ht hw hj) hu.1 (pair_nn ht hw hp') ?_ ?_
  · refine cross_pointwise ht hw ?_
    intro y hy z hz r h₀
    rw [opt_cross hs B hy hz] at h₀
    exact h y z hy.1 (hy.2.trans_lt hz) r h₀
  rw [hu.2,opt_mass]
  refine (he.const_mul _).congr' ?_
  filter_upwards [hi] with j hj
  exact (pair_int ht (w_int hs) hl hr hj).2.symm

end Planar.XT
