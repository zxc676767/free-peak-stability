import JGTVLayer

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

theorem scaled_slice (ha : 0 < a) (hr : 0<r) (hf : Law s f) (hg : Law s g) (y : ℝ) :
    scaled a r f g y = delta (slice f a y) (slice g (a/r) y) * (a*Real.exp (-y)) := by
  let E := slice f a y
  let F := slice g (a/r) y
  let w := a*Real.exp (-y)
  have hw : 0<w := mul_pos ha (Real.exp_pos _)
  have hE : IsCompact E := hf.compact_ge hw
  have hF : IsCompact F := hg.compact_ge (mul_pos (div_pos ha hr) (Real.exp_pos _))
  have hi {A B : Set (Space n)} (hA : IsCompact A) (hB : IsCompact B) :
      Integrable ((A \ B).indicator (fun _ => w)) volume :=
    (integrable_indicator_iff (hA.measurableSet.diff hB.measurableSet)).mpr
      (integrableOn_const.mpr (Or.inr (lt_of_le_of_lt (measure_mono diff_subset) hA.measure_lt_top)))
  have he : (fun x => |PR.layer a f (y,x)-r*PR.layer (a/r) g (y,x)|) =
      fun x => (E \ F).indicator (fun _ => w) x + (F \ E).indicator (fun _ => w) x := by
    funext x
    change |(if x ∈ E then w else 0)-r*(if x ∈ F then a/r*Real.exp (-y) else 0)| = _
    have hq : r*(a/r*Real.exp (-y)) = w := by rw [← mul_assoc,mul_div_cancel₀ _ hr.ne']
    by_cases hx : x ∈ E <;> by_cases hy : x ∈ F <;>
      simp [indicator,hx,hy,hq,abs_of_pos hw]
  rw [scaled,he,integral_add (hi hE hF) (hi hF hE),
    integral_indicator_const _ (hE.measurableSet.diff hF.measurableSet),
    integral_indicator_const _ (hF.measurableSet.diff hE.measurableSet),
    smul_eq_mul,smul_eq_mul,← add_mul]
  rfl


theorem no_above (hf : Law s f) (hy : y<0) : slice f (M f) y = ∅ := by
  refine Set.eq_empty_iff_forall_not_mem.mpr ?_
  intro x hx
  have hp := lt_mul_of_one_lt_right hf.M_eq.1 (Real.one_lt_exp_iff.mpr (neg_pos.mpr hy))
  exact (not_le.mpr hp) (le_trans (show M f*Real.exp (-y) ≤ f x from hx) (hf.M_eq.2 _))

end Planar.JGTV
