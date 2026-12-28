import MKCompact
import MKCount

/-! A continuous transform on the compactified interval with its two endpoint values. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

def transform (I : Set ℝ) (g : ℝ → ℝ) (p : ℝ) :=
  ∫ t in I, g t * project p t

theorem transform_zero (hd : Dom I) (g : ℝ → ℝ) :
    transform I g 0 = ∫ t in I, g t := by
  apply setIntegral_congr_fun hd.isOpen.measurableSet
  intro t ht
  dsimp only
  rw [project_zero (hd.pos _ ht),mul_one]

theorem transform_last (hd : Dom I) (g : ℝ → ℝ) :
    transform I g (lastPoint I) = (∫ t in I, g t*t) / lastPoint I := by
  rw [transform,← integral_div]
  apply setIntegral_congr_fun hd.isOpen.measurableSet
  intro t ht
  dsimp only
  rw [project_last hd ht,mul_div_assoc]

theorem transform_mid (hd : Dom I) (g : ℝ → ℝ) (hx : x ∈ Ioo 0 (lastPoint I)) :
    transform I g x = H I g (unsquash x) / x := by
  rw [transform,H,← integral_div]
  apply setIntegral_congr_fun hd.isOpen.measurableSet
  intro t ht
  dsimp only
  rw [project_mid hd hx (hd.pos _ ht),mul_div_assoc]

theorem project_cont (hy : 0 < y) (b : ℝ) :
    ContinuousOn (fun p => project p y) (Icc 0 b) := by
  unfold project
  exact continuousOn_const.div (continuous_id.max
    ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
    (fun _ hp => (project_pos hp.1 hy).ne')

theorem transform_cont (hd : Dom I) (hg : ContinuousOn g I)
    (hi : IntegrableOn (fun t => (1+t)*|g t|) I) :
    ContinuousOn (transform I g) (Icc 0 (lastPoint I)) := by
  intro x hx
  apply tendsto_integral_filter_of_dominated_convergence
    (F:=fun p t => g t * project p t) (fun t => (1+t)*|g t|) _ _ hi
  · filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with t ht
    exact tendsto_const_nhds.mul (project_cont (hd.pos _ ht) _ x hx)
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact (hg.mul ((project_adm hd hp).cont hd)).aestronglyMeasurable hd.isOpen.measurableSet
  · filter_upwards [self_mem_nhdsWithin] with p hp
    filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((project_adm hd hp).nn t ht),mul_comm]
    exact mul_le_mul_of_nonneg_right (project_bound _ hp.1 (hd.pos t ht)) (abs_nonneg _)

theorem transform_pos (hd : Dom I) (hg : ContinuousOn g I)
    (hi : IntegrableOn (fun t => (1+t)*|g t|) I)
    (hp : ∀ t ∈ I, 0 < g t) (hx : x ∈ Icc 0 (lastPoint I)) :
    0 < transform I g x := by
  have h (t) (ht : t ∈ I) : 0 < g t * project x t :=
    mul_pos (hp _ ht) (div_pos (hd.pos _ ht) (project_pos hx.1 (hd.pos _ ht)))
  have hm := hd.isOpen.measurableSet
  have hint : IntegrableOn (fun t => g t * project x t) I := by
    refine hi.mono' ((hg.mul ((project_adm hd hx).cont hd)).aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with t ht
    rw [Real.norm_of_nonneg (h t ht).le,mul_comm,abs_of_pos (hp t ht)]
    exact mul_le_mul_of_nonneg_right (project_bound _ hx.1 (hd.pos t ht)) (hp _ ht).le
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem hm).mono fun t ht => (h t ht).le) hint).mpr ?_
  exact (hd.isOpen.measure_pos volume hd.nonempty).trans_le
    (measure_mono fun t ht => ⟨(h _ ht).ne',ht⟩)

end Planar.MT

