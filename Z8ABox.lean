import Z7LResult
import PLCompactLaw
import JZLaw
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8A
open ND Dimension
variable {n : ℕ} {f : Space n → ℝ} {x y z a b p q t u v : ℝ}

def cut (f : Space n → ℝ) (t : ℝ) (x : QP.Vec n) :=
  (level f t).indicator f ((JZ.coords n).symm x)

theorem box (h : Law 0 f) (t : ℝ) : PL.Box (cut f t) := by
  have hc := h.level_compact t
  refine ⟨(h.usc.measurable.indicator hc.measurableSet).comp (JZ.coords n).symm.measurable,
    fun _ => indicator_nonneg (fun x _ => h.nonneg x) _,
    (JZ.coords n) '' level f t,M f,hc.image (JZ.coord_cont _),h.M_eq.1.le,?_⟩
  intro x
  by_cases hx : (JZ.coords n).symm x ∈ level f t
  · have hy : x ∈ (JZ.coords n) '' level f t := ⟨_,hx,(JZ.coords n).apply_symm_apply _⟩
    rw [cut,indicator_of_mem hx,indicator_of_mem hy]
    exact h.M_eq.2 _
  · rw [cut,indicator_of_not_mem hx]
    exact indicator_nonneg (fun _ _ => h.M_eq.1.le) _

theorem mass (h : Law 0 f) (hv : 0 < BL.variance f) (t : ℝ) :
    QC.cdf f t = ∫ x, cut f (t * Real.sqrt (BL.variance f) + BL.mean f) x := by
  let s := t * Real.sqrt (BL.variance f) + BL.mean f
  have he : {x | QC.standardized f x ≤ t} =ᵐ[sampling f] level f s := by
    rw [EventuallyEq,sampling,ae_withDensity_iff h.usc.measurable.ennreal_ofReal]
    filter_upwards with x hx
    have hp : 0 < f x := lt_of_not_ge fun l => hx (ENNReal.ofReal_eq_zero.mpr l)
    apply propext
    change x ∈ {z | QC.standardized f z ≤ t} ↔ x ∈ level f s
    simp only [mem_setOf_eq,QC.standardized,h.level_iff,div_le_iff₀ (Real.sqrt_pos.mpr hv),
      sub_le_iff_le_add,s,and_iff_right (show x ∈ positive f from hp)]
  have hm := (h.level_compact s).measurableSet
  have hvv : MeasurePreserving (JZ.coords n) volume volume :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin n)
  rw [QC.cdf,Measure.real,measure_congr he,sampling,withDensity_apply _ hm,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable.integrableOn (Eventually.of_forall h.nonneg),
    ENNReal.toReal_ofReal (integral_nonneg h.nonneg),← integral_indicator hm,
    ← hvv.integral_comp']
  simp [cut,s]

theorem cut_cmp (h : Law 0 f) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (he : a*x+b*y=z) (u v : QP.Vec n) :
    cut f x u ^ a * cut f y v ^ b ≤ cut f z (a • u+b • v) := by
  let e := (JZ.coords n).symm
  have hn := (box h z).nn (a • u+b • v)
  by_cases hx : e u ∈ level f x
  · by_cases hy : e v ∈ level f y
    · have hz : e (a • u+b • v) ∈ level f z := h.level_mix ha.le hb.le hab
        (by simpa [Ref.T] using he) _ hx _ hy
      change (level f x).indicator f (e u) ^ a * (level f y).indicator f (e v) ^ b ≤
        (level f z).indicator f (e (a • u+b • v))
      rw [indicator_of_mem hx,indicator_of_mem hy,indicator_of_mem hz]
      have hl := (h.shape.2.1 rfl).2 (h.level_iff.mp hx).1 (h.level_iff.mp hy).1 ha.le hb.le hab
      have h₁ : 0 < f (e u) := (h.level_iff.mp hx).1
      have h₂ : 0 < f (e v) := (h.level_iff.mp hy).1
      have h₃ : 0 < f (e (a • u+b • v)) := (h.level_iff.mp hz).1
      rw [Real.rpow_def_of_pos h₁,Real.rpow_def_of_pos h₂,← Real.exp_add,
        ← Real.exp_log h₃,Real.exp_le_exp]
      simpa only [smul_eq_mul,mul_comm] using hl
    · rw [show cut f y v = 0 from indicator_of_not_mem hy _,Real.zero_rpow hb.ne',mul_zero]
      exact hn
  · rw [show cut f x u = 0 from indicator_of_not_mem hx _,Real.zero_rpow ha.ne',zero_mul]
    exact hn

theorem mix (h : Law 0 f) (hv : 0 < BL.variance f) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (x y : ℝ) :
    QC.cdf f x ^ a * QC.cdf f y ^ b ≤ QC.cdf f (a*x+b*y) := by
  rw [mass h hv,mass h hv,mass h hv]
  apply PL.tensor (fun h k hk => PL.prekopa h k hk) ha hb hab (box h _) (box h _) (box h _)
  exact cut_cmp h ha hb hab (by linear_combination BL.mean f * hab)

end Planar.Z8A
