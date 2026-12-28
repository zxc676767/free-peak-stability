import Pattern

/-! Prefix comparison for an arbitrary bounded nondecreasing multiplier.
Horizontal cuts reduce its contribution to the nonnegative primitive of
the kernel on subintervals. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Compare

variable {b : ℝ} {z f : ℝ → ℝ}

private theorem lower_cut (hb : b ∈ J) (hm : MonotoneOn z (Ioo 0 b)) (u : ℝ) :
    ∃ x ∈ Icc (0:ℝ) b, ({t | z t < u} ∩ Ioo 0 b : Set ℝ) =ᵐ[volume] Ioo 0 x := by
  let S := insert (0:ℝ) ({t | z t < u} ∩ Ioo 0 b)
  have hn : S.Nonempty := ⟨0,mem_insert _ _⟩
  have hB : b ∈ upperBounds S := by
    rintro t (ht|ht)
    · rw [ht]; exact hb.1.le
    · exact ht.2.2.le
  have hbd : BddAbove S := ⟨b,hB⟩
  refine ⟨sSup S,⟨le_csSup hbd (mem_insert _ _), csSup_le hn hB⟩,?_⟩
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ sSup S := by rw [ae_iff]; simp
  filter_upwards [hne] with t ht
  apply propext
  constructor
  · intro h
    exact ⟨h.2.1,lt_of_le_of_ne (le_csSup hbd (Or.inr h)) ht⟩
  · intro h
    obtain ⟨y,hy,hty⟩ := exists_lt_of_lt_csSup hn h.2
    rcases hy with hy|hy
    · rw [hy] at hty
      exact (not_lt_of_ge h.1.le hty).elim
    have hi : t ∈ Ioo (0:ℝ) b := ⟨h.1,hty.trans hy.2.2⟩
    exact ⟨(hm hi hy.2 hty.le).trans_lt hy.1,hi⟩

theorem monotone_prefix (hb : b ∈ J) (hz : Nice z) (hm : MonotoneOn z (Ioo 0 b))
    (hf : Integrable f unitM) (h0 : ∫ s in (0:ℝ)..b, f s = 0)
    (hp : ∀ t ∈ Ioc (0:ℝ) b, 0 ≤ ∫ s in (0:ℝ)..t, f s) :
    (∫ t in (0:ℝ)..b, z t*f t) ≤ 0 := by
  obtain ⟨M,hM⟩ := hz.bdd
  let m := volume.restrict (Ioo (0:ℝ) b)
  let ν := volume.restrict (Ioo (-M) M)
  let g (t u : ℝ) := if z t < u then f t else 0
  have sub : Ioo (0:ℝ) b ⊆ J := Ioo_subset_Ioo le_rfl hb.2.le
  have hi : Integrable f m := hf.mono_measure (Measure.restrict_mono sub le_rfl)
  have hfi : Integrable (fun t => z t * f t) m :=
    (mul_int hf hz).mono_measure (Measure.restrict_mono sub le_rfl)
  have hν : Integrable (fun _ => (1:ℝ)) ν :=
    integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)
  have hg : Integrable (Function.uncurry g) (m.prod ν) := by
    have h : Integrable (fun z : ℝ × ℝ => f z.1) (m.prod ν) := by
      simpa only [mul_one] using hi.mul_prod hν
    have e : Function.uncurry g =
        ({v : ℝ × ℝ | z v.1 < v.2} : Set _).indicator (fun v => f v.1) := by
      ext v; simp only [Function.uncurry,g,Set.indicator,mem_setOf_eq]
    rw [e]
    exact h.indicator (measurableSet_lt (hz.meas.comp measurable_fst) measurable_snd)
  have hnn : 0 ≤ ∫ t, ∫ u, g t u ∂ν ∂m := by
    rw [integral_integral_swap hg]
    apply integral_nonneg
    intro u
    change 0 ≤ ∫ t, g t u ∂m
    have he : (fun t => g t u) = {t | z t < u}.indicator f := by
      ext t; simp only [g,Set.indicator,mem_setOf_eq]
    obtain ⟨x,hx,heq⟩ := lower_cut hb hm u
    rw [he,show m = volume.restrict (Ioo (0:ℝ) b) from rfl,
      setIntegral_indicator (measurableSet_lt hz.meas measurable_const),
      inter_comm,Measure.restrict_congr_set heq,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.1]
    rcases hx.1.eq_or_lt with he|he
    · rw [← he]; simp
    · exact hp _ ⟨he,hx.2⟩
  have e : (fun t => ∫ u, g t u ∂ν) =ᵐ[m] (fun t => M*f t - z t*f t) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    have hu := abs_le.mp (hM t (sub ht))
    have eg : g t = (Ioi (z t)).indicator (fun _ => f t) := by
      ext u; simp only [g,Set.indicator,mem_Ioi]
    rw [eg,integral_indicator_const _ measurableSet_Ioi,smul_eq_mul,
      show ν = volume.restrict (Ioo (-M) M) from rfl,
      measureReal_restrict_apply' measurableSet_Ioo,inter_comm,Ioo_inter_Ioi,
      max_eq_right hu.1,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hu.2),sub_mul]
  rw [integral_congr_ae e,integral_sub (hi.const_mul M) hfi,integral_const_mul] at hnn
  rw [intervalIntegral.integral_of_le hb.1.le,integral_Ioc_eq_integral_Ioo] at h0 ⊢
  change (∫ t, f t ∂m) = 0 at h0
  rw [h0,mul_zero] at hnn
  exact sub_nonneg.mp hnn

end Planar.Compare
