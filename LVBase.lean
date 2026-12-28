import LTResult
import LNCover
import LOMap
import LREnergy
import LQPoincare

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}

structure Transport (A C : Set (Space n)) (X Y : Space n → Space n) : Prop where
  a : PR.Solid A
  c : PR.Solid C
  unit : volume.real A = 1
  mem : ∀ x, X x ∈ A
  lx : LipschitzWith 2 X
  ly : LipschitzWith 2 Y
  sum : ∀ x, X x + Y x = 2 • x
  symm : ∀ x, DifferentiableAt ℝ X x →
    ∀ u v, ⟪fderiv ℝ X x u, v⟫ = ⟪u, fderiv ℝ X x v⟫
  cut : ∀ S ⊆ C, MeasurableSet S →
    (1:ℝ≥0∞) ≤ volume (X '' S)+volume (Y '' (C \ S))

theorem exists_transport (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B)
    (hA : volume.real A=1) (hB : volume.real B=1) :
    ∃ X Y, Transport A (JS.mix A B (1/2)) X Y := by
  obtain ⟨f,g,h⟩ := LN.potential_exists ha.compact hb.compact ha.convex hA hB
  obtain ⟨X,Y,hx,hl,hk,hs,hh,hc⟩ := LO.transport ha h
  have hm := LT.mix_solid ha hb (JS.mix_lb hn ha hb hA hB (r:=1/2) (by norm_num))
  exact ⟨X,Y,ha,hm,hA,hx,hl,hk,hs,hh,hc⟩

def deficit (X Y : Space n → Space n) (x : Space n) :=
  1-min (jac X x) (jac Y x)

theorem deficit_meas (X Y : Space n → Space n) : Measurable (deficit X Y) :=
  measurable_const.sub ((measurable_jac X).min (measurable_jac Y))

theorem Transport.loss (h : Transport A C X Y) :
    ∀ᵐ x, (gap X x)^2/2 ≤ deficit X Y x ∧ deficit X Y x ≤ 1 := by
  filter_upwards [ae_estimate h.lx h.ly h.sum h.symm] with x hx
  exact ⟨by unfold deficit;linarith only [hx],sub_le_self _ (le_min (abs_nonneg _) (abs_nonneg _))⟩

theorem Transport.loss_int (h : Transport A C X Y) :
    IntegrableOn (deficit X Y) C := by
  have hi : IntegrableOn (fun _ : Space n => (1:ℝ)) C :=
    integrableOn_const.mpr (Or.inr h.c.compact.measure_lt_top)
  refine hi.integrable.mono' (deficit_meas _ _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae h.loss] with x hx
  rw [Real.norm_of_nonneg ((by positivity : 0≤(gap X x)^2/2).trans hx.1)]
  exact hx.2

theorem Transport.loss_bound (h : Transport A C X Y) :
    (∫ x in C, deficit X Y x) ≤ volume.real C-1 := by
  have hi : IntegrableOn (fun _ : Space n => (1:ℝ)) C :=
    integrableOn_const.mpr (Or.inr h.c.compact.measure_lt_top)
  have hh : 1 ≤ ∫ x in C, 1-deficit X Y x := by
    have hu : IntegrableOn (fun x => 1 - deficit X Y x) C := hi.integrable.sub h.loss_int.integrable
    rw [← ENNReal.one_le_ofReal,ofReal_integral_eq_lintegral_ofReal hu.integrable ?_]
    · simp only [deficit,sub_sub_cancel]
      exact one_le_min h.c.compact.measurableSet h.lx h.ly h.cut
    filter_upwards [ae_restrict_of_ae h.loss] with x hx
    exact sub_nonneg.mpr hx.2
  rw [integral_sub hi h.loss_int,setIntegral_const,smul_eq_mul,mul_one] at hh
  linarith only [hh]

theorem Transport.square (h : Transport A C X Y) :
    IntegrableOn (fun x => (gap X x)^2) C ∧
    (∫ x in C, (gap X x)^2) ≤ 2*(volume.real C-1) := by
  have ht : (fun x => (gap X x)^2) ≤ᵐ[volume.restrict C] (fun x => 2*deficit X Y x) := by
    filter_upwards [ae_restrict_of_ae h.loss] with x hx
    linarith only [hx.1]
  have hu := h.loss_int.integrable.const_mul 2
  have hv : IntegrableOn (fun x => (gap X x)^2) C := by
    refine hu.mono' ((gap_int h.c.compact h.lx).aemeasurable.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ht] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hv,(integral_mono_ae hv hu ht).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.loss_bound (by norm_num)

end Planar.LV

