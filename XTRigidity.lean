import XTResult
import XTConvergence
import XTControl

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.XT
open Ref
variable {n : ℕ} {s t m B y z : ℝ} {e : ℕ → ℝ → ℝ}

theorem surplus_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hi : ∀ᶠ j in atTop, IntegrableOn (e j) (Ioi 0))
    (hp : ∀ᶠ j in atTop, ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0≤e j y)
    (h : ∀ y z : ℝ, 0<y → y<z → ∀ r : ℝ, r<B*((T s y)⁻¹-(T s z)⁻¹) →
      ∀ᶠ j in atTop, r≤e j y/(Real.exp (-y)*T s y^n)+e j z/(Real.exp (-z)*T s z^n))
    (hB : 0≤B) (he : Tendsto (fun j => ∫ y in Ioi 0, e j y) atTop (𝓝 (B*spread n s))) :
    Tendsto (fun j => ∫ y in Ioi 0, surplus (e j) (optimum n s B) y) atTop (𝓝 0) := by
  have hu := pair_convergence hn hs hi hp h hB he
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have hJ := FG.J_pos hs
  let ε := δ/2/FG.J n s 0
  have hε : 0<ε := div_pos (half_pos hδ) hJ
  obtain ⟨hA,hC⟩ := opt_test hn hs B hε
  have hl := ((hu.div_const (∫ y in Ioi (cut n s), test (w n s) (optimum n s B) ε y)).const_add
    (ε*(∫ y in Ioi 0, w n s y))).add
      (hu.div_const (∫ y in Ioc 0 (cut n s), test (w n s) (optimum n s B) ε y))
  have h₁ : ε*(∫ y in Ioi 0, w n s y)=δ/2 := by unfold ε; rw [mass,div_mul_cancel₀ _ hJ.ne']
  rw [zero_div,zero_div,add_zero,add_zero,h₁] at hl
  filter_upwards [hi,hp,hl.eventually_lt_const (half_lt_self hδ)] with j hj hj' hu'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => le_max_right _ _)]
  rw [←h₁] at hu'
  exact (control (cut_spec hs).1 hε (w_int hs) hj (opt_int hn hs B)
    (fun _ hy => w_pos n s hy) hj' hA hC).trans_lt hu'

theorem mass_of_l1 {μ : Measure ℝ} {f : ℝ → ℝ} (hi : ∀ᶠ j in atTop, Integrable (e j) μ)
    (hf : Integrable f μ)
    (h : Tendsto (fun j => ∫ y, |e j y-f y| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ y, e j y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hi,h.eventually_lt_const hε] with j hj hu
  rw [Real.dist_eq,←integral_sub hj hf]
  exact abs_integral_le_integral_abs.trans_lt hu

/-- The asymptotic lower bound is attained precisely by sequences converging
    strongly in L¹ to the median absolute deviation density. -/
theorem rigidity (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hi : ∀ᶠ j in atTop, IntegrableOn (e j) (Ioi 0))
    (hp : ∀ᶠ j in atTop, ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0≤e j y)
    (h : ∀ y z : ℝ, 0<y → y<z → ∀ r : ℝ, r<B*((T s y)⁻¹-(T s z)⁻¹) →
      ∀ᶠ j in atTop, r≤e j y/(Real.exp (-y)*T s y^n)+e j z/(Real.exp (-z)*T s z^n)) (hB : 0≤B) :
    Tendsto (fun j => ∫ y in Ioi 0, e j y) atTop (𝓝 (B*spread n s)) ↔
    Tendsto (fun j => ∫ y in Ioi 0, |e j y - optimum n s B y|) atTop (𝓝 0) := by
  constructor
  · intro he
    have hu := surplus_limit hn hs hi hp h hB he
    have ht := (hu.const_mul 2).sub (he.sub_const (B*spread n s))
    rw [mul_zero,sub_self,sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hi] with j hj
    rw [error_eq hj (opt_int hn hs B),opt_mass]
  intro he
  rw [←opt_mass]
  exact mass_of_l1 hi (opt_int hn hs B) he

end Planar.XT
