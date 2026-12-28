import NJTranslate
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

local instance ballFinite (x : Space n) (r : ℝ) :
    IsFiniteMeasure (volume.restrict (closedBall x r)) :=
  isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne

def mass (n : ℕ) (r : ℝ) := volume.real (closedBall (0:Space n) r)
def window (r : ℝ) (F : Space n → Space n) (x : Space n) := ∫ u in closedBall x r, F u

theorem mass_eq (x : Space n) (r : ℝ) : volume.real (closedBall x r) = mass n r := by
  rw [Measure.real,Measure.addHaar_closedBall_center]
  rfl

theorem mass_pos (n : ℕ) (hr : 0<r) : 0 < mass n r :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ hr).ne' measure_closedBall_lt_top.ne

theorem window_eq (F : Space n → Space n) (x y : Space n) (r : ℝ) :
    window r F (x+y) = ∫ u in closedBall x r, F (u+y) := by
  rw [window,← integral_indicator measurableSet_closedBall,
    ← integral_add_right_eq_self _ y,← integral_indicator measurableSet_closedBall]
  simp only [Set.indicator_apply,mem_closedBall,dist_add_right]

theorem window_c (r : ℝ) (hF : LipschitzWith L F) : Continuous (window r F) := by
  refine LipschitzWith.continuous (K:=(mass n r).toNNReal*L) ?_
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  have hi (z) : IntegrableOn (fun u => F (u+z)) (closedBall 0 r) :=
    (hF.continuous.comp (continuous_id'.add continuous_const)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hw (z) : window r F z = ∫ u in closedBall 0 r, F (u+z) := by
    simpa using window_eq F 0 z r
  rw [hw,hw,← integral_sub (hi x) (hi y)]
  have hr : 0 ≤ mass n r := measureReal_nonneg
  rw [NNReal.coe_mul,Real.coe_toNNReal _ hr,mul_assoc]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hm : (∫ _ in closedBall (0:Space n) r, L*‖x-y‖) = mass n r*(L*‖x-y‖) := by
    rw [setIntegral_const,smul_eq_mul];rfl
  rw [← hm]
  refine integral_mono ((hi x).integrable.sub (hi y).integrable).norm (integrable_const _) ?_
  exact fun u => by simpa using hF.norm_sub_le (u+x) (u+y)

theorem window_shift (hr : 0<r) (hF : LipschitzWith L F)
    (hc : IsCompact C) (hv : Convex ℝ C)
    (hx : closedBall x r ⊆ C) (hy : closedBall y r ⊆ C) :
    ‖window r F y-window r F x‖^2 ≤ mass n r *
      (‖y-x‖^2 * ∫ z in C, energy F z) := by
  let B := closedBall x r
  let d := y-x
  have hb := isCompact_closedBall x r
  have hm : (volume.restrict B).real univ = mass n r := by
    rw [Measure.real,Measure.restrict_apply_univ,← Measure.real]
    exact mass_eq _ _
  have hi : Continuous (fun z => F (z+d)) :=
    hF.continuous.comp (continuous_id'.add continuous_const)
  have hj := (hi.sub hF.continuous)
  have h := jensen (μ:=volume.restrict B) (hm.symm ▸ mass_pos n hr)
    (hj.continuousOn.integrableOn_compact hb)
    ((hj.norm.pow 2).continuousOn.integrableOn_compact hb)
  rw [integral_sub (hi.continuousOn.integrableOn_compact hb)
    (hF.continuous.continuousOn.integrableOn_compact hb),hm,← window_eq F x d] at h
  rw [show x+d=y by unfold d;abel] at h
  refine h.trans (mul_le_mul_of_nonneg_left
    (shift_segment (u:=d) hF hb hc ?_ le_rfl) (mass_pos n hr).le)
  intro t ht z hz
  have hz' : z+d∈closedBall y r := by
    rw [mem_closedBall,dist_eq_norm,show z+d-y=z-x by unfold d;abel,← dist_eq_norm]
    exact mem_closedBall.mp hz
  have hp := hv (hx hz) (hy hz') (sub_nonneg.mpr ht.2) ht.1.le
    (show 1-t+t=(1:ℝ) by ring)
  rwa [smul_add,sub_smul,one_smul,show z-t • z+(t • z+t • d)=z+t • d by abel] at hp

end Planar.NJ

