import FGReference
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.XT
open Ref
variable {n : ℕ} {s t m B y z : ℝ} {e : ℕ → ℝ → ℝ}

def w (n : ℕ) (s y : ℝ) := Real.exp (-y)*T s y^n

def loss (n : ℕ) (s m y : ℝ) := w n s y * |(T s y)⁻¹-m|

theorem w_pos (n : ℕ) (s : ℝ) (hy : 0<y) : 0<w n s y :=
  mul_pos (Real.exp_pos _) (pow_pos (T_pos s hy) _)

theorem w_cont (n : ℕ) (s : ℝ) : Continuous (w n s) :=
  (Real.continuous_exp.comp continuous_neg).mul ((T_continuous s).pow n)

theorem w_int (hs : 0<1+(n:ℝ)*s) : IntegrableOn (w n s) (Ioi 0) := by
  simpa only [pow_zero,mul_one,w] using BP.ref_int hs (by decide : 0≤2)

theorem mass (n : ℕ) (s : ℝ) : (∫ y in Ioi 0, w n s y) = FG.J n s 0 := by
  simp only [FG.J,BP.moment,pow_zero,mul_one,w]

theorem w_inv (hn : 0<n) (s : ℝ) (hy : 0<y) :
    w n s y*(T s y)⁻¹ = w (n-1) s y := by
  unfold w
  rw [show T s y^n=T s y^(n-1)*T s y by rw [←pow_succ,Nat.sub_add_cancel hn],
    ←mul_assoc,mul_inv_cancel_right₀ (T_pos s hy).ne']

theorem loss_int (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (m : ℝ) :
    IntegrableOn (loss n s m) (Ioi 0) := by
  refine ((w_int (smaller hs (Nat.sub_le n 1))).sub ((w_int hs).mul_const m)).abs.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change |w (n-1) s y - w n s y*m| = _
  rw [←w_inv hn s hy,←mul_sub,abs_mul,abs_of_pos (w_pos n s hy)]
  rfl

theorem split {f : ℝ → ℝ} (ht : 0<t) (hf : IntegrableOn f (Ioi 0)) :
    (∫ y in Ioi 0, f y) = (∫ y in Ioc 0 t, f y) + ∫ y in Ioi t, f y := by
  have h : Disjoint (Ioc 0 t) (Ioi t) := disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 hy
  simpa only [Ioc_union_Ioi_eq_Ioi ht.le] using
    setIntegral_union h measurableSet_Ioi (hf.mono_set Ioc_subset_Ioi_self)
      (hf.mono_set (Ioi_subset_Ioi ht.le))

theorem half_exists (hs : 0<1+(n:ℝ)*s) :
    ∃ t>0, (∫ y in Ioc 0 t, w n s y) = FG.J n s 0/2 := by
  have hp := FG.J_pos hs
  have hc := intervalIntegral.continuous_primitive (μ:=volume)
    (fun a b => (w_cont n s).intervalIntegrable a b) 0
  have hl := intervalIntegral_tendsto_integral_Ioi 0 (w_int hs) tendsto_id
  rw [mass] at hl
  obtain ⟨u,hu,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hl.eventually_const_lt (half_lt_self hp))).exists
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hu.le hc.continuousOn
    (show FG.J n s 0/2 ∈ _ from ⟨by simpa using (half_pos hp).le,h.le⟩)
  dsimp only at he
  have ht' : 0<t := ht.1.lt_of_ne (by
    intro h₀
    rw [←h₀,intervalIntegral.integral_same] at he
    exact (half_pos hp).ne he)
  rw [intervalIntegral.integral_of_le ht'.le] at he
  exact ⟨t,ht',he⟩

/-- Height quantile for the volume-weighted reference profile. -/
def cut (n : ℕ) (s : ℝ) := if h : 0<1+(n:ℝ)*s then (half_exists h).choose else 0

def median (n : ℕ) (s : ℝ) := (T s (cut n s))⁻¹

def spread (n : ℕ) (s : ℝ) := ∫ y in Ioi 0, loss n s (median n s) y

theorem cut_spec (hs : 0<1+(n:ℝ)*s) :
    0<cut n s ∧ (∫ y in Ioc 0 (cut n s), w n s y) = FG.J n s 0/2 ∧
    (∫ y in Ioi (cut n s), w n s y) = FG.J n s 0/2 := by
  rw [cut,dif_pos hs]
  obtain ⟨ht,he⟩ := (half_exists hs).choose_spec
  refine ⟨ht,he,?_⟩
  have h := split ht (w_int hs)
  rw [mass,he] at h
  linarith only [h]

end Planar.XT
