import NAMono
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NA
open Dimension ND Ref JS HG HI
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

theorem delta_measurable {U V : ℝ → Set (Space n)}
    (hu : Monotone U) (hv : Monotone V)
    (hU : ∀ y, IsCompact (U y)) (hV : ∀ y, IsCompact (V y)) :
    Measurable (fun y => HG.delta (U y) (V y)) := by
  have aux {W : ℝ → Set (Space n)} (hw : Monotone W) (hW : ∀ y, IsCompact (W y)) :
      Measurable (fun y => volume.real (W y)) :=
    Monotone.measurable (fun _ y h => measureReal_mono (hw h) (hW y).measure_lt_top.ne)
  have hI := aux (W:=fun y => U y ∩ V y) (fun _ _ h => inter_subset_inter (hu h) (hv h))
    (fun y => (hU y).inter (hV y))
  have he : (fun y => HG.delta (U y) (V y)) =
      fun y => volume.real (U y) + volume.real (V y) - 2 * volume.real (U y ∩ V y) := by
    ext y
    have ha := measureReal_inter_add_diff (hV y).measurableSet (μ:=volume) (hU y).measure_lt_top.ne
    have hb := measureReal_inter_add_diff (hU y).measurableSet (μ:=volume) (hV y).measure_lt_top.ne
    rw [inter_comm] at hb
    unfold HG.delta
    linarith
  rw [he]
  exact ((aux hu hU).add (aux hv hV)).sub (measurable_const.mul hI)

theorem slice_mono (g : Space n → ℝ) (ha : 0<a) : Monotone (HI.slice g a) := by
  intro x y h p hp
  exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h)) ha.le) hp
end Planar.NA
