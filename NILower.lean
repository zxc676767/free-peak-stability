import NIBudget

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

open ND BP BL Ref
variable {m : ℕ} {D : Motion (m+2) ι} {P : Polynomial ℝ}

namespace Motion

/-- Transfer any first-order free-peak separation estimate on this concrete
family to the small-deficit modulus, with the exact second-order divisor. -/
theorem Spectrum.lower (hP : D.Spectrum P) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hc : 0<(D.X P)^2-D.Z P) (b : ℝ)
    (h : ∀ d<b, ∀ᶠ t in 𝓝[>] (0:ℝ), d*t ≤ FP.dist s (D.lawFn s t)) :
    ((b/Real.sqrt ((D.X P)^2-D.Z P) : ℝ) : EReal) ≤
      liminf (fun ε => ((FP.modulus (m+2) s ε/Real.sqrt ε : ℝ) : EReal)) (𝓝[>] (0:ℝ)) := by
  obtain ⟨g,hg,ht,he⟩ := hP.exact hs hc
  by_contra! hv
  obtain ⟨r,hr,hr'⟩ := EReal.lt_iff_exists_real_btwn.mp hv
  have hp := Real.sqrt_pos.mpr hc
  obtain ⟨d,hd,hd'⟩ := exists_between ((lt_div_iff₀ hp).mp (EReal.coe_lt_coe_iff.mp hr'))
  have hr'' := (lt_div_iff₀ hp).mpr hd
  rw [div_eq_mul_one_div d] at hr''
  apply not_le_of_gt hr
  refine le_liminf_of_le (h:=?_)
  filter_upwards [self_mem_nhdsWithin,he,hg.eventually (h d hd'),
    (ht.const_mul d).eventually_const_lt hr''] with ε hε h₁ h₂ h₃
  apply EReal.coe_le_coe_iff.mpr
  refine h₃.le.trans ?_
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (h₂.trans h₁.2.2.1) (Real.sqrt_nonneg _)

end Motion

end Planar.NI
