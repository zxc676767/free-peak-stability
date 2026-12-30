import Z8CBridge

/-! Quantile convergence, including the entire interval of ranks
at the limiting atom, and convergence in mean square. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8C
open ND Dimension JA
set_option maxHeartbeats 1200000
variable {n : ℕ} {f : Space n → ℝ} {a t u v : ℝ}
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1
variable {N : ℕ → ℕ} {g : ∀ j, Space (N j) → ℝ}

theorem extremal_mono (ha : 0 < a) (hu : 0 < u) (huv : u ≤ v) :
    extremal a u ≤ extremal a v :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (max_le_max (div_le_div_of_nonneg_right
      (add_le_add (Real.log_le_log hu huv) le_rfl) ha.le) le_rfl)
    (one_div_nonneg.mpr (Real.sqrt_nonneg _)))

theorem extremal_cont (ha : 0 < a) (hu : 0 < u) : ContinuousAt (extremal a) u := by
  unfold extremal cap
  fun_prop (disch := positivity)

private theorem below_rank (ha : 0 < a) (hu : u ∈ I) (ht : t < extremal a u) :
    unitM.real {s | extremal a s ≤ t} < u := by
  have he := ((extremal_cont ha hu.1).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Iio u))).eventually_const_lt ht
  have hp : ∀ᶠ v in 𝓝[<] u, 0 < v :=
    (eventually_gt_nhds hu.1).filter_mono nhdsWithin_le_nhds
  have hq : ∀ᶠ v in 𝓝[<] u, v < u := self_mem_nhdsWithin
  obtain ⟨v,hv,h₁,h₂⟩ := (he.and (hp.and hq)).exists
  have hs : {s | extremal a s ≤ t} ∩ I ⊆ Ioo (0:ℝ) v := by
    intro s h
    exact ⟨h.2.1,lt_of_not_ge (fun h' => hv.not_le ((extremal_mono ha h₁ h').trans h.1))⟩
  rw [unitM,measureReal_restrict_apply (measurableSet_le (ext_meas _) measurable_const)]
  apply lt_of_le_of_lt (measureReal_mono hs (by simp [Real.volume_Ioo]))
  rwa [Measure.real,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal h₁.le]

private theorem above_rank (ha : 0 < a) (hu : u ∈ I) (ht : extremal a u < t) :
    u < unitM.real {s | extremal a s ≤ t} := by
  have he := ((extremal_cont ha hu.1).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi u))).eventually_lt_const ht
  have hp : ∀ᶠ v in 𝓝[>] u, v < 1 :=
    (eventually_lt_nhds hu.2).filter_mono nhdsWithin_le_nhds
  have hq : ∀ᶠ v in 𝓝[>] u, u < v := self_mem_nhdsWithin
  obtain ⟨v,hv,h₁,h₂⟩ := (he.and (hp.and hq)).exists
  have hs : Ioo (0:ℝ) v ⊆ {s | extremal a s ≤ t} ∩ I := by
    intro s h
    exact ⟨(extremal_mono ha h.1 h.2.le).trans hv.le,h.1,h.2.trans h₁⟩
  rw [unitM,measureReal_restrict_apply (measurableSet_le (ext_meas _) measurable_const)]
  apply lt_of_lt_of_le _ (measureReal_mono hs (measure_ne_top_of_subset
    inter_subset_right (by simp [Real.volume_Ioo])))
  rwa [Measure.real,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal (hu.1.trans h₂).le]

/-- No uniqueness or optimality hypothesis is needed. The quantile of the
limit is continuous throughout (0,1), even at the end of its flat part. -/
theorem Weak.at_rank (hf : ∀ j, Law 0 (g j)) (ha : 0 < a) (hw : Weak g a)
    (hu : u ∈ I) : Tendsto (fun j => quantile (Z8A.law (g j)) u)
      atTop (𝓝 (extremal a u)) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨x,h₁,h₂⟩ : ∃ x, t < x ∧ x < extremal a u ∧ x ≠ edge a := by
      obtain ⟨x,hx,hx'⟩ := exists_between ht
      by_cases h : x = edge a
      · obtain ⟨z,hz,hz'⟩ := exists_between hx
        exact ⟨z,hz,hz'.trans hx', (hz'.trans_eq h).ne⟩
      exact ⟨x,hx,hx',h⟩
    filter_upwards [(hw x h₂.2).eventually_lt_const (below_rank ha hu h₂.1)] with j hj
    exact h₁.trans (lt_of_not_ge (fun he => hj.not_le ((Z8A.qle (hf j) hu x).mp he)))
  intro t ht
  obtain ⟨x,hx,hx'⟩ := exists_between ht
  have he : edge a < x := lt_of_le_of_lt
    (le_add_of_nonneg_right (mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))
      (cap_mem ha hu).1)) hx
  filter_upwards [(hw x he.ne').eventually_const_lt (above_rank ha hu hx)] with j hj
  exact ((Z8A.qle (hf j) hu x).mpr hj.le).trans_lt hx'

theorem extremal_square (ha : 0 < a) :
    Integrable (fun u => extremal a u^2) unitM ∧
    (∫ u, extremal a u^2 ∂unitM) = 1 := by
  obtain ⟨hi,hj,h₁,h₂⟩ := cap_moments ha
  have he : extremal a = fun u => (cap a u-M a)/Real.sqrt (V a) := by
    ext u
    unfold extremal edge
    ring
  obtain ⟨hk,hl⟩ := Ref.square_center hi hj (M a)
  simp only [he,div_pow,Real.sq_sqrt (Vpos ha).le]
  refine ⟨hk.div_const _,?_⟩
  rw [integral_div,hl,h₁,h₂,div_eq_iff (Vpos ha).ne']
  ring

theorem quantile_square (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f) :
    Integrable (fun u => quantile (Z8A.law f) u^2) unitM ∧
    (∫ u, quantile (Z8A.law f) u^2 ∂unitM) = 1 := by
  obtain ⟨_,hi,_,he⟩ := qmom hn hf hv 0
  simpa [Xq] using And.intro hi he

/-- The square of the quantile distance in the common-rank coupling. -/
def discrepancy (f : Space n → ℝ) (a u : ℝ) :=
  (quantile (Z8A.law f) u-extremal a u)^2

def Strong (g : ∀ j, Space (N j) → ℝ) (a : ℝ) :=
  Tendsto (fun j => ∫ u, discrepancy (g j) a u ∂unitM) atTop (𝓝 0)

private def trunc (f : Space n → ℝ) (a u : ℝ) :=
  min ((quantile (Z8A.law f) u+extremal a u)^2) (4*extremal a u^2)

private theorem trunc_meas (f : Space n → ℝ) (a : ℝ) :
    Measurable (trunc f a) :=
  (((quantile_meas _).add (ext_meas _)).pow_const _).min
    (measurable_const.mul ((ext_meas _).pow_const _))

private theorem trunc_bound (f : Space n → ℝ) (a u : ℝ) :
    ‖trunc f a u‖ ≤ 4*extremal a u^2 := by
  rw [trunc,Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) (by positivity))]
  exact min_le_right _ _

theorem discrepancy_int (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (ha : 0 < a) : Integrable (discrepancy f a) unitM := by
  have hx := (quantile_square hn hf hv).1
  have hy := (extremal_square ha).1
  have hi := (hx.const_mul 2).add (hy.const_mul 2)
  apply hi.mono' (((quantile_meas _).sub (ext_meas _)).pow_const _).aestronglyMeasurable
  filter_upwards with u
  simp only [discrepancy,Real.norm_eq_abs,Pi.add_apply]
  rw [abs_of_nonneg (sq_nonneg _)]
  linarith only [sq_nonneg (quantile (Z8A.law f) u+extremal a u)]

private theorem parallelogram (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (ha : 0 < a) :
    (∫ u, discrepancy f a u ∂unitM) ≤ 4-(∫ u, trunc f a u ∂unitM) := by
  obtain ⟨hx,h₁⟩ := quantile_square hn hf hv
  obtain ⟨hy,h₂⟩ := extremal_square ha
  have hi := discrepancy_int hn hf hv ha
  have hj : Integrable (trunc f a) unitM := (hy.const_mul 4).mono'
    (trunc_meas f a).aestronglyMeasurable (Eventually.of_forall (trunc_bound f a))
  have he := integral_mono (hi.add hj) ((hx.const_mul 2).add (hy.const_mul 2)) (by
    intro u
    simp only [Pi.add_apply,discrepancy,trunc]
    linarith only [min_le_left ((quantile (Z8A.law f) u+extremal a u)^2)
      (4*extremal a u^2)])
  simp only [Pi.add_apply] at he
  rw [integral_add hi hj,integral_add (hx.const_mul 2) (hy.const_mul 2),
    integral_const_mul,integral_const_mul,h₁,h₂] at he
  linarith only [he]

theorem Weak.strong (hn : ∀ j, 0 < N j) (hf : ∀ j, Law 0 (g j))
    (hv : ∀ j, 0 < BL.variance (g j)) (ha : 0 < a) (hw : Weak g a) :
    Strong g a := by
  obtain ⟨hi,he⟩ := extremal_square ha
  have h : Tendsto (fun j => ∫ u, trunc (g j) a u ∂unitM) atTop
      (𝓝 (∫ u, 4*extremal a u^2 ∂unitM)) := by
    apply tendsto_integral_of_dominated_convergence (fun u => 4*extremal a u^2)
    · exact fun j => (trunc_meas _ _).aestronglyMeasurable
    · exact hi.const_mul _
    · exact fun j => Eventually.of_forall (trunc_bound _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hq := hw.at_rank hf ha hu
    have h₁ := ((hq.add_const (extremal a u)).pow 2).min
      (tendsto_const_nhds (x:=4*extremal a u^2))
    rw [show (extremal a u+extremal a u)^2 = 4*extremal a u^2 by ring,min_self] at h₁
    exact h₁
  rw [integral_const_mul,he,mul_one] at h
  have he' := h.const_sub 4
  rw [sub_self] at he'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he'
    (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun j => parallelogram (hn j) (hf j) (hv j) ha)

theorem Strong.weak (hn : ∀ j, 0 < N j) (hf : ∀ j, Law 0 (g j))
    (hv : ∀ j, 0 < BL.variance (g j)) (ha : 0 < a) (hs : Strong g a) :
    Weak g a := by
  intro x hx
  apply tendsto_of_subseq_tendsto
  intro ns hns
  unfold Strong at hs
  obtain ⟨l,_,he⟩ := OA.ae_extract (f:=fun j => discrepancy (g (ns j)) a)
    (fun _ _ => sq_nonneg _)
    (Eventually.of_forall (fun j => discrepancy_int (hn _) (hf _) (hv _) ha))
    (hs.comp hns)
  refine ⟨l,weak_of_ae (g:=fun j => g (ns (l j))) (fun j => hf _) ha ?_ x hx⟩
  filter_upwards [he] with u hu
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq,discrepancy,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using hu.sqrt

theorem weak_iff_strong (hn : ∀ j, 0 < N j) (hf : ∀ j, Law 0 (g j))
    (hv : ∀ j, 0 < BL.variance (g j)) (ha : 0 < a) :
    Weak g a ↔ Strong g a :=
  ⟨Weak.strong hn hf hv ha, Strong.weak hn hf hv ha⟩

theorem maximal_iff_strong (hn : ∀ j, 0 < N j) (hf : ∀ j, Law 0 (g j))
    (hv : ∀ j, 0 < BL.variance (g j))
    (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a) :
    Tendsto (fun j => QC.kol (g j)) atTop (𝓝 (Z8B.score a)) ↔ Strong g a :=
  (Iff.intro (weak_of_maximal hn hf hv ha hm) (Weak.maximal hn hf hv ha hm)).trans
    (weak_iff_strong hn hf hv ha)

/-- The global ratio classification still requires the quantitative
estimate above the variance cutoff. -/
theorem AboveGap.strong_classification (h : AboveGap)
    (hn : ∀ j, 0 < N j) (hf : ∀ j, Law 0 (g j))
    (hv : ∀ j, 0 < BL.variance (g j))
    (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a) :
    Tendsto (fun j => ratio (g j)) atTop (𝓝 (Z8B.score a)) ↔
      Tendsto N atTop atTop ∧ Strong g a :=
  (h.classification hn hf hv ha hm).trans
    (and_congr_right' (weak_iff_strong hn hf hv ha))

end Planar.Z8C