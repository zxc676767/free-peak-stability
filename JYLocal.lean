import JYBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

theorem local_power (hr : MT.Adm (BP.interval s) R) (hx : 0 < x)
    (hy : y ∈ BP.interval s) (hxy : x ≤ y) :
    IntegrableOn (slopeN n R) (Ioc x y) ∧
    (∫ t in Ioc x y, slopeN n R t) = R y ^ n - R x ^ n := by
  have hd := MT.domain s
  have hc : ConvexOn ℝ (BP.interval s) (-R) := hr.conc.neg
  have hi : Icc x y ⊆ BP.interval s := fun _ ht => hd.lower hy (hx.trans_le ht.1) ht.2
  have hj : IntervalIntegrable (MT.rd R) volume x y :=
    ((hr.rd_anti hd).mono (by rw [uIcc_of_le hxy];exact hi)).intervalIntegrable
  have hk : ContinuousOn (fun z => (n:ℝ)*R z^(n-1)) (uIcc x y) := by
    rw [uIcc_of_le hxy]
    exact continuousOn_const.mul (((hr.cont hd).mono hi).pow _)
  have he : IntervalIntegrable (slopeN n R) volume x y := by
    simpa only [slopeN,mul_comm (MT.rd R _)] using hj.mul_continuousOn hk
  refine ⟨he.1,?_⟩
  rw [← intervalIntegral.integral_of_le hxy]
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f:=fun t => R t ^ n)
    hxy (((hr.cont hd).mono hi).pow _) _ he
  intro t ht
  have hh := hc.hasDerivWithinAt_rightDeriv_of_mem_interior
    (by rw [hd.isOpen.interior_eq]; exact hi (Ioo_subset_Icc_self ht) : t ∈ interior (BP.interval s))
  have hh' : HasDerivWithinAt R (MT.rd R t) (Ioi t) t := by
    simpa only [Pi.neg_apply,neg_neg,MT.rd] using hh.neg
  exact hh'.pow n

theorem limit_peak (hf : Law s f) (hn : 0 < n) {c : ℕ → ℝ}
    (hc : ∀ i, c i ∈ BP.interval s) (ha : Antitone c) (ht : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun i => radius s f (c i)^n) atTop (𝓝 (radius s f 0 ^ n)) := by
  have he : (⋂ i, K s f (c i)) = K s f 0 := by
    ext x
    rw [mem_iInter,K_iff hf (by simp)]
    constructor
    · intro h
      have hh := fun i => (K_iff hf (hc i).2).mp (h i)
      exact ⟨(hh 0).1,ge_of_tendsto ht (Eventually.of_forall fun i => (hh i).2)⟩
    intro h i
    exact (K_iff hf (hc i).2).mpr ⟨h.1,h.2.trans (hc i).1.le⟩
  have hm : Antitone fun i => K s f (c i) := by
    intro i j hij x hx
    obtain ⟨hp,hx'⟩ := (K_iff hf (hc j).2).mp hx
    exact (K_iff hf (hc i).2).mpr ⟨hp,hx'.trans (ha hij)⟩
  have hk (i) : IsCompact (K s f (c i)) := hf.level_compact _
  have hu := tendsto_measure_iInter_atTop
    (μ:=(volume : Measure (Space n))) (fun i => (hk i).measurableSet.nullMeasurableSet)
    hm ⟨0,(hk 0).measure_lt_top.ne⟩
  rw [he] at hu
  simp_rw [radius_power hf hn,Measure.real]
  exact (ENNReal.tendsto_toReal (hf.level_compact _).measure_lt_top.ne |>.comp hu).const_mul _

end Planar.JY
