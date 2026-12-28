import LDProb
import FGQuantileBuild

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {s t c d u r : ℝ}

attribute [local instance] unit_prob

/-- Mean-one height under the ordinary tilted probability. -/
def Z (s t : ℝ) := ((1+2*s)/2) * T s t

/-- Mean-one height under the joint radial and height probability. -/
def W (s : ℝ) (z : ℝ × ℝ) := 2*z.1*Z s z.2

def QData (s : ℝ) (F L : ℝ → ℝ) :=
  (∃ E, FG.QuantileData (ν s) (Z s) E F) ∧
  (∃ D, FG.QuantileData (unit.prod (ν s)) (W s) D L)

theorem ν_ae {p : ℝ → Prop} (hp : ∀ᵐ t ∂pos, p t) : ∀ᵐ t ∂ν s, p t :=
  hp.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr
    (withDensity_absolutelyContinuous _ _))

theorem ν_T_pos (s : ℝ) : ∀ᵐ t ∂ν s, 0 < T s t :=
  ν_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => T_pos s ht)

theorem unit_ae : ∀ᵐ r ∂unit, r ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc

theorem Z_int (hs : 0<1+2*s) : Integrable (Z s) (ν s) :=
  (T_int hs).const_mul _

theorem Z_meas (s : ℝ) : Measurable (Z s) :=
  measurable_const.mul (T_continuous s).measurable

theorem Z_pos (hs : 0<1+2*s) : ∀ᵐ t ∂ν s, 0 < Z s t :=
  (ν_T_pos s).mono fun _ ht => mul_pos (by positivity) ht

theorem Z_mass (hs : 0<1+2*s) : (∫ t, Z s t ∂ν s) = 1 := by
  have hh := FG.J_next (n:=1) (s:=s) (by norm_num;linarith)
  norm_num at hh
  unfold Z
  rw [integral_const_mul,ν_integral,pdf_T_mass,hh]
  have := J1_pos hs
  field_simp
  ring

theorem Z_atomless (hs : 0<1+2*s) (x : ℝ) : ∀ᵐ t ∂ν s, Z s t ≠ x := by
  apply ν_ae
  have hi : Function.Injective (Z s) := fun _ _ h =>
    (T_strict s).injective (mul_left_cancel₀ (show (1+2*s)/2 ≠ 0 by positivity) h)
  have h : Set.Subsingleton {t | ¬ Z s t ≠ x} := by
    intro a ha b hb
    exact hi ((not_not.mp ha).trans (not_not.mp hb).symm)
  exact ae_iff.mpr (h.measure_zero (volume.restrict _))

theorem twice_int : Integrable (fun r : ℝ => 2*r) unit := by
  have h := JW.R_int 2
  unfold JW.R at h
  simpa using h

theorem twice_mass : (∫ r, 2*r ∂unit) = 1 := by
  simpa [JW.R] using JW.R_mass (n:=2) (by norm_num)

theorem W_int (hs : 0<1+2*s) : Integrable (W s) (unit.prod (ν s)) :=
  twice_int.mul_prod (Z_int hs)

theorem W_meas (s : ℝ) : Measurable (W s) :=
  (measurable_const.mul measurable_fst).mul ((Z_meas s).comp measurable_snd)

theorem W_nn (hs : 0<1+2*s) : ∀ᵐ z ∂unit.prod (ν s), 0 ≤ W s z := by
  letI := ν_prob hs
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae unit_ae,
    Measure.quasiMeasurePreserving_snd.ae (Z_pos hs)] with z hr ht
  exact mul_nonneg (mul_nonneg (by norm_num) hr.1.le) ht.le

theorem W_mass (hs : 0<1+2*s) : (∫ z, W s z ∂unit.prod (ν s)) = 1 := by
  letI := ν_prob hs
  exact (integral_prod_mul _ _).trans (by rw [twice_mass,Z_mass hs,one_mul])

theorem W_atomless (hs : 0<1+2*s) (x : ℝ) :
    ∀ᵐ z ∂unit.prod (ν s), W s z ≠ x := by
  letI := ν_prob hs
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · exact (measurableSet_eq_fun (W_meas s) measurable_const).compl
  filter_upwards [unit_ae] with r hr
  filter_upwards [Z_atomless hs (x / (2*r))] with t ht
  have hp := hr.1
  exact fun e => ht ((eq_div_iff (by positivity : 2*r ≠ 0)).mpr
    ((mul_comm _ _).trans e))

theorem QData_exists (hs : 0<1+2*s) :
    ∃ F L, QData s F L ∧
      ∃! c : ℝ, c ∈ Ioo (-1:ℝ) 1 ∧ 0 < FG.objective F L c ∧
        IsMaxOn (FG.objective F L) (Icc (-1:ℝ) 1) c := by
  letI := ν_prob hs
  obtain ⟨E,F,D,L,hf,hl,_,_,hm⟩ := FG.unique_for_laws (Z_int hs) (Z_meas s)
    ((Z_pos hs).mono fun _ ht => ht.le) (Z_mass hs) (Z_atomless hs)
    (W_int hs) (W_meas s) (W_nn hs) (W_mass hs) (W_atomless hs)
  exact ⟨F,L,⟨⟨E,hf⟩,⟨D,hl⟩⟩,hm⟩

end Planar.LB

