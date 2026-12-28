import Plus
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Continuous

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Compare

abbrev J := Ioo (0:ℝ) 1
def wt (q : ℝ) (w : ℝ → ℝ) (s : ℝ) := s^(q-1)*w s
def avg (q : ℝ) (w : ℝ → ℝ) (t : ℝ) :=
  q*(∫ s in (0:ℝ)..t, wt q w s)/t^q
def speed (q : ℝ) (w : ℝ → ℝ) (t : ℝ) := q*(w t-avg q w t)/t
def accel (q : ℝ) (w : ℝ → ℝ) (t d : ℝ) :=
  t*d - (q+1)*(w t-avg q w t)

structure Kernel (q : ℝ) (w : ℝ → ℝ) : Prop where
  cont : ∀ t ∈ J, ContinuousAt w t
  int : Integrable (wt q w) unitM

variable {q b t : ℝ} {w : ℝ → ℝ}

theorem interval {f : ℝ → ℝ} (h : Integrable f unitM)
    {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y ≤ 1) : IntervalIntegrable f volume x y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy,integrableOn_Ioc_iff_integrableOn_Ioo]
  exact h.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo h0 h1) le_rfl)

theorem avg_deriv (hw : Kernel q w) (ht : t ∈ J) :
    HasDerivAt (avg q w) (speed q w t) t := by
  have h := ht.1
  have hpow := Real.rpow_pos_of_pos h q
  have hc : ∀ x ∈ J, ContinuousAt (wt q w) x :=
    fun x hx => (Real.hasDerivAt_rpow_const (p := q-1) (Or.inl hx.1.ne')).continuousAt.mul (hw.cont x hx)
  have hm : StronglyMeasurableAtFilter (wt q w) (𝓝 t) volume :=
    ⟨J, isOpen_Ioo.mem_nhds ht,
      (show ContinuousOn (wt q w) J from fun x hx => (hc x hx).continuousWithinAt).aestronglyMeasurable
        measurableSet_Ioo⟩
  have hi := intervalIntegral.integral_hasDerivAt_right
    (interval hw.int le_rfl h.le ht.2.le) hm (hc t ht)
  convert (hi.const_mul q).div (Real.hasDerivAt_rpow_const (p:=q) (Or.inl h.ne')) hpow.ne' using 1
  unfold speed avg
  simp only [wt]
  rw [Real.rpow_sub h, Real.rpow_one]
  field_simp
  ring

theorem speed_right (hw : Kernel q w) (ht : t ∈ J) {d : ℝ}
    (hd : HasDerivWithinAt w d (Ioi t) t) :
    HasDerivWithinAt (speed q w) (q*accel q w t d/t^2) (Ioi t) t := by
  convert ((hd.sub (avg_deriv hw ht).hasDerivWithinAt).const_mul q).div
    (hasDerivAt_id' t).hasDerivWithinAt ht.1.ne' using 1
  unfold speed accel
  have h := ht.1
  field_simp
  ring

structure Curve (q b : ℝ) (w : ℝ → ℝ) : Prop extends Kernel q w where
  inc : ∀ t ∈ J, ∃ d, HasDerivWithinAt w d (Ioi t) t ∧ 0 ≤ accel q w t d ∧
      (b < t → 0 < accel q w t d)

theorem right_mono {f : ℝ → ℝ} (hc : ContinuousOn f J)
    (hd : ∀ t ∈ J, ∃ d, HasDerivWithinAt f d (Ioi t) t ∧ 0 ≤ d ∧ (b < t → 0 < d)) :
    MonotoneOn f J ∧ ∀ x ∈ J, ∀ y ∈ J, b ≤ x → x < y → f x < f y := by
  have hmono : MonotoneOn f J := by
    intro x hx y hy hxy
    have sub : Icc x y ⊆ J := Icc_subset_Ioo hx.1 hy.2
    apply image_le_of_deriv_right_le_deriv_boundary (f := fun _ => f x) (f' := fun _ => 0)
      (B := f) (B' := fun z => derivWithin f (Ioi z) z)
      continuousOn_const (fun t _ => (hasDerivAt_const t _).hasDerivWithinAt)
      le_rfl (hc.mono sub) _ _ (right_mem_Icc.mpr hxy)
    · intro t ht
      obtain ⟨d,h,_,_⟩ := hd t (sub (Ico_subset_Icc_self ht))
      dsimp only
      rw [h.derivWithin (uniqueDiffWithinAt_Ioi _)]
      exact h.Ici_of_Ioi
    · intro t ht
      obtain ⟨d,h,h0,_⟩ := hd t (sub (Ico_subset_Icc_self ht))
      dsimp only
      rw [h.derivWithin (uniqueDiffWithinAt_Ioi _)]
      exact h0
  refine ⟨hmono, ?_⟩
  intro x hx y hy hb hxy
  apply lt_of_le_of_ne (hmono hx hy hxy.le)
  intro he
  obtain ⟨t,hxt,hty⟩ := exists_between hxy
  have ht : t ∈ J := ⟨hx.1.trans hxt,hty.trans hy.2⟩
  have hc' : f =ᶠ[𝓝 t] (fun _ => f x) := by
    filter_upwards [Ioo_mem_nhds hxt hty] with s hs
    have h : s ∈ J := ⟨hx.1.trans hs.1,hs.2.trans hy.2⟩
    exact le_antisymm ((hmono h hy hs.2.le).trans he.ge) (hmono hx h hs.1.le)
  obtain ⟨d,h,_,hp⟩ := hd t ht
  have hzero := ((hasDerivAt_const t (f x)).congr_of_eventuallyEq hc').hasDerivWithinAt
    (s := Ioi t)
  exact (hp (hb.trans_lt hxt)).ne ((hzero.derivWithin (uniqueDiffWithinAt_Ioi t)).symm.trans
    (h.derivWithin (uniqueDiffWithinAt_Ioi t)))

theorem Curve.rising (hw : Curve q b w) (hq : 0 < q) :
    MonotoneOn (speed q w) J ∧
    ∀ x ∈ J, ∀ y ∈ J, b ≤ x → x < y → speed q w x < speed q w y := by
  apply right_mono
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_const.mul ((hw.cont x hx).sub
      (avg_deriv hw.toKernel hx).continuousAt)).div continuousAt_id hx.1.ne'
  · intro x hx
    obtain ⟨d,h,h0,hp⟩ := hw.inc x hx
    have := hx.1
    exact ⟨_,speed_right hw.toKernel hx h,by positivity,fun hb => by have := hp hb; positivity⟩

theorem Curve.conv (hw : Curve q b w) (hq : 0 < q) : ConvexOn ℝ J (avg q w) := by
  have hd (x) (hx : x ∈ J) := avg_deriv hw.toKernel hx
  refine MonotoneOn.convexOn_of_deriv (convex_Ioo _ _) (fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [(hd x (interior_subset hx)).deriv, (hd y (interior_subset hy)).deriv]
  exact (hw.rising hq).1 (interior_subset hx) (interior_subset hy) hxy

end Planar.Compare
