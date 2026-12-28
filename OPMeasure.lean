import OPPolar
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}
open NJ
local notation "Ipos" => Ioi (0:ℝ)
variable [Nontrivial (Space n)]

theorem lift_bound (hR : 0<R) (hs : MeasurableSet S) (hS : S ⊆ closedBall 0 R) :
    ∃ c : ℝ≥0∞, c≠∞ ∧ (volume.restrict S).map dir ≤ c • σ n := by
  let e := homeomorphUnitSphereProd (Space n)
  have he := (volume : Measure (Space n)).measurePreserving_homeomorphUnitSphereProd
  have hm := (measurableSet_singleton (0:Space n)).compl
  let k := Module.finrank ℝ (Space n)-1
  let I := Iio (⟨R+1,by exact show 0 < R+1 by positivity⟩ : Ipos)
  refine ⟨Measure.volumeIoiPow k I,?_,?_⟩
  · rw [show I=Iio _ from rfl,Measure.volumeIoiPow_apply_Iio]
    exact ENNReal.ofReal_ne_top
  rw [Measure.le_iff]
  intro F hF
  have hU := (dir_meas hF).inter hs
  rw [Measure.map_apply dir_meas hF,Measure.restrict_apply (dir_meas hF),
    Measure.smul_apply,smul_eq_mul,mul_comm,← Measure.prod_prod,← he.map_eq,
    Measure.map_apply he.measurable (hF.prod measurableSet_Iio)]
  conv_lhs =>
    rw [← restrict_compl_singleton (μ:=(volume : Measure (Space n))) (0:Space n),
      ← map_comap_subtype_coe hm,Measure.map_apply measurable_subtype_coe hU]
  apply measure_mono
  intro x hx
  refine ⟨by rw [← dir_val];exact hx.1,?_⟩
  have hx' := mem_closedBall_zero_iff.mp (hS hx.2)
  exact show ‖x.1‖ < R+1 from hx'.trans_lt (lt_add_one _)

theorem lift_int {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : (volume.restrict S).map dir ≤ c • σ n)
    {f : Dir n → ℝ} (hf : Integrable f (σ n)) :
    IntegrableOn (f ∘ dir) S :=
  ((hf.smul_measure hc).mono_measure h).comp_measurable dir_meas

theorem lift_le {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : (volume.restrict S).map dir ≤ c • σ n)
    {f : Dir n → ℝ} (hf : Integrable f (σ n)) (hp : ∀ᵐ ω ∂σ n, 0 ≤ f ω) :
    (∫ x in S, f (dir x)) ≤ c.toReal * (∫ ω, f ω ∂σ n) := by
  have hi := hf.smul_measure hc
  rw [← integral_map dir_meas.aemeasurable (hi.mono_measure h).1]
  exact (integral_mono_measure h (Measure.ae_smul_measure hp _) hi).trans_eq
    (by rw [integral_smul_measure,smul_eq_mul])

end Planar.OP
