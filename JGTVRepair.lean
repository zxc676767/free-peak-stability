import JGTVOffset

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

/-- The fixed geometry loss, independent of the peak and of the law. -/
def stretch (n : ℕ) (a b : ℝ) := ((b+b)/(b-a))^n

theorem stretch_bounds (hb : 0<b) (hab : a<b) (hc : 0≤c) (hcb : c≤b) (n : ℕ) :
    0 < stretch n a b ∧ ((b+c)/(b-a))^n ≤ stretch n a b := by
  have hp := sub_pos.mpr hab
  unfold stretch
  exact ⟨by positivity,pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (add_le_add_left hcb b) hp.le) n⟩

theorem vol_gap {U V : Set (Space n)} (hU : IsCompact U) (hV : IsCompact V) :
    volume.real V ≤ volume.real U + delta U V := by
  have hi := measureReal_inter_add_diff hU.measurableSet (μ:=volume) hV.measure_lt_top.ne
  have hj := measureReal_mono (μ:=volume) (inter_subset_right : V ∩ U ⊆ U) hU.measure_lt_top.ne
  rw [delta]
  linarith only [hi,hj,(measureReal_nonneg : 0≤volume.real (U \ V))]

theorem hull_control (hf : Law s f) (hk : 0<k) (hc : 0≤c) (hcb : c≤b) (z : Space n)
    (ha : a ∈ BP.interval s) (hb : b ∈ BP.interval s) (hab : a<b)
    (hsmall : delta (body s f k c z a) (body s f k c z b) < volume.real (body s f k c z b)) :
    let H := body s f k c z
    volume.real (augment (H b)) ≤ (1+stretch n a b)*volume.real (H b) := by
  intro H
  have hV := body_solid hf hk hc z hb
  have hvol := vol_gap hV.compact (augment_solid hV).compact
  have hh := correct_origin hf hc hk z ha hb hab hsmall
  have hp := stretch_bounds hb.1 hab hc hcb n
  rw [add_mul,one_mul]
  exact hvol.trans (add_le_add_left (hh.trans
    (mul_le_mul hp.2 hsmall.le (delta_nn _ _) hp.1.le)) _)

end Planar.JGTV
