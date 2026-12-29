import JPArray
import JAAdd

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7P
open QP
variable {m k : ℕ} {c γ d a u v x y : ℝ}

/-- Initial coordinate, curvature reserve and affine scale. -/
def first (c e : ℝ) := 1 - Real.exp (-(1-c)*e)
def reserve (c : ℝ) := c/(1-c)
def scale (d x : ℝ) := 1+d*x
def stretch (γ d x : ℝ) := scale d x ^ γ
def L (c d e : ℝ) := Real.log (scale d (first c e))
def M (c d : ℝ) := ∫ e, L c d e ∂CX.noise
def lat (c γ d : ℝ) (k : ℕ) (e : ℝ) := c*(e-1) + k*γ*(L c d e - M c d)
def latLaw (c γ d : ℝ) (k : ℕ) := CX.noise.map (lat c γ d k)
def budget (w : ℕ → ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, w i
def centeredLaw (c γ d : ℝ) (w : ℕ → ℝ) (k : ℕ) :=
  JP.plus (latLaw c γ d k) (JA.center (budget w k))
def source := CX.noise.prod iidSeq
instance source_prob : IsProbabilityMeasure source := by unfold source;infer_instance
def block (c γ d : ℝ) (w : ℕ → ℝ) (z : ℝ × SeqR) : SeqR
  | 0 => first c z.1
  | i+1 => stretch γ d (first c z.1) * JA.out (w i) (z.2 i)
def part (c γ d : ℝ) (w : ℕ → ℝ) (k : ℕ) := source.map (pre (k+1) ∘ block c γ d w)
theorem first_mem (hc : c < 1) {e : ℝ} (he : 0 ≤ e) : first c e ∈ Ico 0 1 :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr hc.le)) he)),sub_lt_self _ (Real.exp_pos _)⟩

theorem scale_pos (hd : 0 ≤ d) (hx : 0 ≤ x) : 0 < scale d x := by
  unfold scale;positivity

theorem stretch_pos (hd : 0 ≤ d) (hx : 0 ≤ x) : 0 < stretch γ d x :=
  Real.rpow_pos_of_pos (scale_pos hd hx) _

theorem first_meas (c : ℝ) : Measurable (first c) := by unfold first;fun_prop
theorem stretch_meas (γ d : ℝ) : Measurable (stretch γ d) := by unfold stretch scale;fun_prop
theorem L_meas (c d : ℝ) : Measurable (L c d) := by unfold L scale first;fun_prop
theorem lat_meas (c γ d : ℝ) (k : ℕ) : Measurable (lat c γ d k) := by
  unfold lat; have h := L_meas c d;fun_prop
instance lat_prob (c γ d : ℝ) (k : ℕ) : IsProbabilityMeasure (latLaw c γ d k) :=
  isProbabilityMeasure_map (lat_meas _ _ _ _).aemeasurable
instance center_prob (c γ d : ℝ) (w : ℕ → ℝ) (k : ℕ) :
    IsProbabilityMeasure (centeredLaw c γ d w k) := by unfold centeredLaw;infer_instance
theorem block_meas (c γ d : ℝ) {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) : Measurable (block c γ d w) := by
  apply measurable_pi_lambda
  rintro (_|i)
  · exact (first_meas _).comp measurable_fst
  exact ((stretch_meas _ _).comp ((first_meas _).comp measurable_fst)).mul
    (((JA.take_mp (hw i)).measurable.pow_const _).comp ((measurable_pi_apply _).comp measurable_snd))

end Planar.Z7P
