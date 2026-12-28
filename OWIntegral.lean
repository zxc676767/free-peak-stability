import OWSlack
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OW
open OP
variable {n : ℕ} {r R a x h y z α c β ε d D : ℝ}
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] {X H Y : Ω → ℝ}

def gap (α β : ℝ) (X H Y : Ω → ℝ) (w : Ω) : ℝ :=
  X w + (H w-X w)/α - β*Y w

theorem integral_gap (hn : 0<n) (hr : 0<r) (ha : 0<a) (hα : a≤α)
    (hX : Continuous X) (hH : Continuous H) (hY : Continuous Y)
    (h₁ : ∫ w, X w^n ∂μ = c) (h₂ : ∫ w, H w^n ∂μ = c) (h₃ : ∫ w, Y w^n ∂μ = c)
    (hray : ∀ w, r ≤ X w ∧ X w ≤ R ∧ 0 < H w ∧ |H w-X w|≤a*r ∧
      r ≤ β*Y w ∧ 0 ≤ gap α β X H Y w ∧ gap α β X H Y w ≤ ε) :
    r^(n-1)*(∫ w, (gap α β X H Y w)^2 ∂μ) ≤
      ε*((1-β^n)*c+R^n*penalty n/(a*r)^2*(∫ w,(H w-X w)^2 ∂μ)) := by
  have hi {f : Ω → ℝ} (hc : Continuous f) : Integrable f μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hX' := hi (hX.pow n)
  have hH' := hi (hH.pow n)
  have hY' := hi (hY.pow n)
  have hq := hi ((hH.sub hX).pow 2)
  set p := R^n*penalty n/(a*r)^2
  have hu := (hX'.add ((hH'.sub hX').div_const α)).sub (hY'.const_mul (β^n))
  have hv := (hu.add (hq.const_mul p)).const_mul ε
  have hw : Continuous (gap α β X H Y) := by unfold gap; fun_prop
  have ht := integral_mono ((hi (hw.pow 2)).const_mul (r^(n-1))) hv
    (fun w => by
      obtain ⟨h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := hray w
      exact ray_bound hn hr h₄ h₅ ha hα h₆ h₇ rfl h₈ (sub_nonneg.mp h₉) h₁₀)
  simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,Pi.div_apply] at ht
  erw [integral_const_mul,integral_const_mul,integral_add hu (hq.const_mul p),
    integral_const_mul,integral_sub (hX'.add ((hH'.sub hX').div_const α))
    (hY'.const_mul (β^n)),integral_add hX' ((hH'.sub hX').div_const α),
    integral_const_mul,integral_div,integral_sub hH' hX',h₁,h₂,h₃,
    sub_self,zero_div,add_zero,← one_sub_mul] at ht
  exact ht

end Planar.OW
