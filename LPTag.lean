import LPContact

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

abbrev Index := Fin 4 × ℝ
def base : Measure Index := (Measure.count (α:=Fin 4)).prod volume

def bit (i : Fin 4) := ({i}:Set (Fin 4)).indicator (fun _ => (1:ℝ))

def tag (i : Fin 4) (g : ℝ → ℝ) (ω : Index) := bit i ω.1 * g ω.2

theorem bit_nn (i j : Fin 4) : 0≤bit i j := by
  simp only [bit,indicator]
  split <;> simp

theorem tag_int (i : Fin 4) {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (tag i g) base := by
  have hi : Integrable (bit i) Measure.count :=
    (integrable_const _).indicator (measurableSet_singleton _)
  exact hi.smul_prod hg

theorem tag_eval (i : Fin 4) (g : ℝ → ℝ) :
    (∫ ω, tag i g ω ∂base) = ∫ x, g x := by
  unfold tag base
  rw [integral_prod_mul,bit,integral_indicator (measurableSet_singleton _),
    setIntegral_const]
  simp [Measure.real]

def unit (l r : ℝ) := (Ioo l r).indicator (fun _ => (1:ℝ))

theorem unit_nn (l r x : ℝ) : 0 ≤ unit l r x := by
  simp only [unit,indicator]
  split <;> simp

theorem unit_int (l r : ℝ) : Integrable (unit l r) := by
  rw [unit,integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_const.mpr (Or.inr (measure_lt_top_mono Ioo_subset_Icc_self
    isCompact_Icc.measure_lt_top))

theorem unit_eval {l r : ℝ} (h : l≤r) : (∫ x, unit l r x) = r-l := by
  rw [unit,integral_indicator measurableSet_Ioo,setIntegral_const,Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr h),smul_eq_mul,mul_one]

end Planar.LP
