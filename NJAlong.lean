import NJPolar
import NJInterior
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

local notation "Ipos" => Ioi (0:ℝ)
variable {g : Space n → ℝ} {ω : Dir n}

def coeff (n : ℕ) (m : ℝ) := (m^(Module.finrank ℝ (Space n)-1))⁻¹

theorem coeff_pos (n : ℕ) (hm : 0 < m) : 0 < coeff n m := by unfold coeff;positivity

theorem along_bound (hm : 0<m) (ha : m≤a)
    (hi : IntegrableOn (along z g ω) Ipos) (hg : ∀ x, 0≤g x)
    {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t)
    (he : ∀ t∈Ioc a b, f t = g (z+t • ω.1)) :
    (∫ t in Ioc a b, f t) ≤ coeff n m * rad z g ω := by
  have hs : Ioc a b ⊆ Ipos := fun _ ht => lt_trans (hm.trans_le ha) ht.1
  have ht : (∫ t in Ioc a b, along z g ω t) ≤ rad z g ω :=
    setIntegral_mono_set hi (Eventually.of_forall fun t =>
      smul_nonneg (by exact zero_le _) (hg _)) (Eventually.of_forall hs)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (coeff_pos n hm).le)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall hf)
    ((hi.mono_set hs).integrable.const_mul _) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc] with t ht
  have hmt := ha.trans ht.1.le
  rw [he t ht,along,weight,NNReal.smul_def,
    Real.coe_toNNReal _ (pow_nonneg (hm.le.trans hmt) _),smul_eq_mul,coeff,
    le_inv_mul_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hmt _) (hg _)

def cost (C : Set (Space n)) (F : Space n → Space n) := C.indicator (energy F)

theorem cost_nonneg (C : Set (Space n)) (F : Space n → Space n) (x) : 0 ≤ cost C F x :=
  indicator_nonneg (fun y _ => energy_nonneg F y) x

theorem cost_int (hc : IsCompact C) (hF : LipschitzWith L F) : Integrable (cost C F) := by
  letI : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  exact IntegrableOn.integrable_indicator (LV.sqgrad_int hF) hc.measurableSet

theorem ray_bound (hF : LipschitzWith L F)
    (hd : ∀ᵐ t ∂volume.restrict Ipos, DifferentiableAt ℝ F (z+t • ω.1))
    (hi : IntegrableOn (along z (cost C F) ω) Ipos)
    (hm : 0<m) (ha : m≤a) (hab : a≤b) (hτ : b-a ≤ 3*τ)
    (hc : ∀ t∈Ioc a b, z+t • ω.1 ∈ C) :
    ‖F (z+b • ω.1)-F (z+a • ω.1)‖^2 ≤
      3*τ * (coeff n m * rad z (cost C F) ω) := by
  have hs : Ioc a b ⊆ Ipos := fun _ ht => lt_trans (hm.trans_le ha) ht.1
  have h := segment_energy hF hab (ae_restrict_of_ae_restrict_of_subset hs hd)
  rw [norm_eq_of_mem_sphere ω,one_pow,one_mul] at h
  have hj : 0 ≤ 3*τ := (sub_nonneg.mpr hab).trans hτ
  exact h.trans (mul_le_mul hτ (along_bound hm ha hi (cost_nonneg _ _)
    (fun _ => energy_nonneg F _) (fun t ht => (indicator_of_mem (hc t ht) _).symm))
    (integral_nonneg fun _ => energy_nonneg _ _) hj)

end Planar.NJ

