import TCInitial

/-! Signed layer cake for an antitone likelihood with integrable product. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {f g X w l : ℝ → ℝ} {a c t u x y z C : ℝ} {n : ℕ}

theorem level_scalar (hg : 0 ≤ x) (a : ℝ) :
    (∫ u in Ioi (0:ℝ), if u < x then a else 0) = x*a := by
  have e : (fun u => if u < x then a else 0) =
      (Iio x).indicator (fun _ => a) := by ext t; simp [indicator]
  rw [e,integral_indicator_const _ measurableSet_Iio,smul_eq_mul,
    Measure.real,Measure.restrict_apply measurableSet_Iio,inter_comm,Ioi_inter_Iio,
    Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hg]

theorem level_integrable (x a : ℝ) :
    IntegrableOn (fun u => if u < x then a else 0) (Ioi (0:ℝ)) := by
  have e : (fun u => if u < x then a else 0) = (Iio x).indicator (fun _ => a) :=
    by ext t; simp [indicator]
  rw [e,IntegrableOn,integrable_indicator_iff measurableSet_Iio,IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio,inter_comm,Ioi_inter_Iio]
  exact integrable_const _

theorem layer_nonpos (hd : Dom I) (hg : ContinuousOn g I) (hn : ∀ x ∈ I, 0 ≤ g x)
    (hm : AntitoneOn g I) (hi : IntegrableOn f I)
    (hj : IntegrableOn (fun t => g t * f t) I) (h₀ : (∫ t in I, f t) = 0)
    (hc : ∀ z ∈ I, (∫ t in Iic z, f t ∂volume.restrict I) ≤ 0) :
    (∫ t in I, g t*f t) ≤ 0 := by
  let μ := volume.restrict I
  let ν := volume.restrict (Ioi (0:ℝ))
  let L := fun t u => if t ∈ I ∧ u < g t then f t else 0
  have hL : Integrable (Function.uncurry L) (μ.prod ν) := by
    have hM : AEStronglyMeasurable (Function.uncurry L) (μ.prod ν) := by
      rw [show Function.uncurry L =
        {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 < g p.1}.indicator (fun p => f p.1) by
          ext p; simp [Function.uncurry,L,indicator]]
      exact hi.aestronglyMeasurable.fst.indicator (slice_pair_open hd hg).measurableSet
    refine (integrable_prod_iff hM).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with t ht
      simpa only [Function.uncurry,L,ht,true_and] using level_integrable (g t) (f t)
    apply hj.integrable.norm.congr
    filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with t ht
    simp only [Function.uncurry,L,ht,true_and,norm_mul,Real.norm_of_nonneg (hn t ht),
      apply_ite norm,norm_zero]
    exact (level_scalar (hn t ht) ‖f t‖).symm
  calc
    _ = ∫ t, ∫ u, L t u ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with t ht
      simp only [L,ht,true_and]
      exact (level_scalar (hn t ht) (f t)).symm
    _ = ∫ u, ∫ t, L t u ∂μ ∂ν := integral_integral_swap (f:=L) hL
    _ ≤ 0 := by
      apply integral_nonpos
      intro u
      change (∫ t, L t u ∂μ) ≤ 0
      rw [show (fun t => L t u) = (sliceSet I g u).indicator f by
        ext t; simp [sliceSet,indicator,L]]
      rw [integral_indicator (slice_open hd hg u).measurableSet]
      exact initial_integral hd hm h₀ hc u

end Planar.TF

