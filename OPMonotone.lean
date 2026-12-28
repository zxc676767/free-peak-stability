import OPCompress
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {Y : Space n → Space n} {S : Set (Space n)} {t : ℝ}
  {P : Space n → Dual n}


/-- A finite assignment maximizing the chosen affine form at each
point. Slight quadratic regularization makes the first map strictly
monotone, while no tie-breaking rule for the selector is needed. -/
structure Select (S : Set (Space n)) (P : Space n → Dual n)
    (Y : Space n → Space n) : Prop where
  meas : Measurable Y
  fin : (range Y).Finite
  strict : ∀ x∈S, ∀ y∈S, x≠y → 0 < (P x-P y) (x-y)
  opt : ∀ x∈S, ∀ y∈S, P x (Y y) ≤ P x (Y x)

theorem Select.injective (h : Select S P Y) (ht : 0≤t) (ht' : t<1) :
    InjOn (flow Y t) S := by
  intro x hx y hy he
  by_contra hn
  have hm : 0≤ (P x-P y) (Y x-Y y) := by
    simp only [ContinuousLinearMap.sub_apply,map_sub]
    linarith only [h.opt x hx y hy,h.opt y hy x hx]
  have hp := add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr ht') (h.strict _ hx _ hy hn))
    (mul_nonneg ht hm)
  have hv : (1-t) • (x-y)+t • (Y x-Y y)=0 := by
    rw [flow_eq,flow_eq] at he
    rw [smul_sub,smul_sub]
    calc
      _ = ((1-t) • x + t • Y x) - ((1-t) • y + t • Y y) := by abel
      _ = 0 := sub_eq_zero.mpr he
  have hu := congrArg (P x-P y) hv
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_zero] at hu
  exact (ne_of_gt hp) hu

theorem Select.bound (h : Select S P Y) (hs : MeasurableSet S) (ht : 0≤t) (ht' : t<1) :
    (volume.restrict S).map (flow Y t) ≤ ENNReal.ofReal (((1-t)^n)⁻¹) • volume := by
  rw [Measure.le_iff]
  intro U hu
  have hm := flow_meas h.meas t
  rw [Measure.map_apply hm hu,Measure.restrict_apply (hm hu),Measure.smul_apply,smul_eq_mul]
  exact (compress ht' h.meas h.fin ((hm hu).inter hs)
    ((h.injective ht ht').mono inter_subset_right)).trans
      (mul_le_mul_of_nonneg_left (measure_mono (image_subset_iff.mpr inter_subset_left)) (zero_le _))

end Planar.OP
