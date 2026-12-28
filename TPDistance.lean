import TPFubini
import TPModel

/-! The lifted distance lower bounds every same-peak comparison.
Nested levels suffice to attain it. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TD
open Ref CX BP ND Dimension BL
variable {n : ℕ} {s m t r a b u v : ℝ} {f g : Space n → ℝ}
variable {K : Set (Space n)} {z x y : Space n}

def value (s : ℝ) (f : Space n → ℝ) :=
  1/2 * ∫ t in Ioi (0:ℝ),
    |p (sampling f) (information f) t - p (Center.cube n) (Center.W n s) t|

theorem value_lower (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hg : Law s g) (he : M g = M f) (hm : mean g = Center.mu n s) :
    value s f ≤ tv f g := by
  letI := hf.sampling_prob
  obtain ⟨hi,hv⟩ := layer_tv hf hg he.symm
  rw [hv,value]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply integral_mono_ae
    ((p_int _ (info_meas hf)).sub (p_int _ (Center.W_measurable n s))).abs.integrableOn hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Pi.sub_apply,← same_lift hg hn hs hm ht]
  exact gap_lower hf hg t

theorem value_exact (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hg : Law s g) (he : M g = M f) (hm : mean g = Center.mu n s)
    (ho : ∀ t > 0, level f t ⊆ level g t ∨ level g t ⊆ level f t) :
    tv f g = value s f := by
  rw [(layer_tv hf hg he.symm).2,value]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  rw [gap_exact hf hg he.symm (ho t ht),same_lift hg hn hs hm ht]

end Planar.TD
