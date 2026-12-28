import OWLimit
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OW
open OP
variable {n : ℕ} {r R a x h y z α c β ε d D : ℝ}
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] {X H Y : Ω → ℝ}


variable {U V W : ℕ → Ω → ℝ} {A B δ : ℕ → ℝ} {f : Ω → ℝ}

theorem velocity_bound (hd : 0<d) (ha : 0<α) (ha' : α≤1) (hy : |y|≤R)
    (hz : z=x+(h-x)/α-β*y) (v : ℝ) :
    ((y-x)/(2*d/α)-v)^2 ≤
      2*((h-x)/(2*d)-v)^2 + z^2/d^2 + ((1-β)/d)^2*R^2 := by
  have e : (y-x)/(2*d/α)-v = (h-x)/(2*d)-v + α*(((1-β)/d)*y-z/d)/2 := by
    rw [hz];field_simp;ring
  rw [e]
  have ht := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at ht
  have hu := mul_le_mul_of_nonneg_left ht (sq_nonneg ((1-β)/d))
  generalize (h-x)/(2*d)-v = u
  generalize (1-β)/d = p at *
  rw [← div_pow]
  generalize z/d = w
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le ha' 2)
    (sq_nonneg (p*y-w))
  linarith only [hu,hm,sq_nonneg (u-α*(p*y-w)/2),sq_nonneg (p*y+w)]

def err (μ : Measure Ω) (X H : Ω → ℝ) (d : ℝ) (f : Ω → ℝ) :=
  ∫ w, ((H w-X w)/d-f w)^2 ∂μ

theorem velocity_integral (hd : 0<d) (ha : 0<α) (ha' : α≤1)
    (hX : Continuous X) (hH : Continuous H) (hY : Continuous Y) (hR : ∀ w, |Y w|≤R)
    (hf : MemLp f 2 μ) :
    err μ X Y (2*d/α) f ≤ 2*err μ X H (2*d) f +
      (∫ w, (gap α β X H Y w)^2 ∂μ)/d^2 + μ.real univ*(((1-β)/d)^2*R^2) := by
  have hi {Z : Ω → ℝ} (hc : Continuous Z) (b : ℝ) :
      Integrable (fun w => ((Z w-X w)/b-f w)^2) μ := by
    have h := (((hc.sub hX).div_const b).memLp_of_hasCompactSupport
      (μ:=μ) (p:=2) (HasCompactSupport.of_compactSpace _)).sub hf
    simpa only [Pi.sub_apply,Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm h.1).mp h
  have hg : Continuous (gap α β X H Y) := by unfold gap; fun_prop
  have h₁ := (hi hH (2*d)).const_mul 2
  have h₂ := ((hg.pow 2).integrable_of_hasCompactSupport (μ:=μ)
    (HasCompactSupport.of_compactSpace _)).div_const (d^2)
  have h₃ := integrable_const (μ:=μ) (((1-β)/d)^2*R^2)
  have ht := integral_mono (hi hY (2*d/α)) ((h₁.add h₂).add h₃)
    (fun w => velocity_bound (β:=β) hd ha ha' (hR w) rfl (f w))
  simp only [Pi.add_apply] at ht
  erw [integral_add (h₁.add h₂) h₃,integral_add h₁ h₂,integral_const_mul,
    integral_div,integral_const,smul_eq_mul] at ht
  exact ht

end Planar.OW
