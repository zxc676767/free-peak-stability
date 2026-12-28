import ZZMode
import XTSpread

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YH
open Ref XT
variable {n : ℕ} {s c d y z : ℝ}

/-- The reciprocal clock has weighted mean q. -/
def q (n : ℕ) (s : ℝ) := (1+(n:ℝ)*s)/(n:ℝ)

def massTo (n : ℕ) (s y : ℝ) := ∫ t in Ioc 0 y, w n s t

theorem massTo_strict (n : ℕ) (s : ℝ) : StrictMonoOn (massTo n s) (Ici 0) := by
  intro u hu v hv huv
  have hu' : 0≤u := hu
  have hv' : 0<v := hu'.trans_lt huv
  have hi := (w_cont n s).intervalIntegrable (μ:=volume)
  have h := intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u v)
  unfold massTo
  rw [←intervalIntegral.integral_of_le hu',←intervalIntegral.integral_of_le hv'.le,←h]
  exact lt_add_of_pos_right _ (intervalIntegral.integral_pos huv (w_cont n s).continuousOn
    (fun _ ht => (w_pos n s (hu'.trans_lt ht.1)).le)
    ⟨v,right_mem_Icc.mpr huv.le,w_pos n s hv'⟩)

theorem b_exists (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    ∃ t>0, (∫ y in Ioc 0 t, w n s y) = (1+c)*FG.J n s 0/2 := by
  have hp := FG.J_pos hs
  have h₀ : 0<(1+c)*FG.J n s 0/2 :=
    half_pos (mul_pos (by linarith only [hc.1]) hp)
  have h₁ : (1+c)*FG.J n s 0/2<FG.J n s 0 := by
    linarith only [mul_lt_mul_of_pos_right hc.2 hp]
  have hcont := intervalIntegral.continuous_primitive (μ:=volume)
    (fun a b => (w_cont n s).intervalIntegrable a b) 0
  have hl := intervalIntegral_tendsto_integral_Ioi 0 (w_int hs) tendsto_id
  rw [mass] at hl
  obtain ⟨u,hu,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (hl.eventually_const_lt h₁)).exists
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hu.le hcont.continuousOn
    (show (1+c)*FG.J n s 0/2 ∈ _ from ⟨by simpa using h₀.le,h.le⟩)
  dsimp only at he
  have ht' : 0<t := ht.1.lt_of_ne (by
    intro hz
    rw [←hz,intervalIntegral.integral_same] at he
    exact h₀.ne he)
  rw [intervalIntegral.integral_of_le ht'.le] at he
  exact ⟨t,ht',he⟩

/-- Quantile of the height at lower probability (1+c)/2. -/
def b (n : ℕ) (s c : ℝ) :=
  if h : 0<1+(n:ℝ)*s ∧ c∈Ioo (-1:ℝ) 1 then (b_exists h.1 h.2).choose else 0

def a (n : ℕ) (s c : ℝ) := (T s (b n s c))⁻¹

theorem b_pos (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) : 0<b n s c := by
  rw [b,dif_pos ⟨hs,hc⟩]
  exact (b_exists hs hc).choose_spec.1

theorem b_mass (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    (∫ y in Ioc 0 (b n s c), w n s y) = (1+c)*FG.J n s 0/2 := by
  rw [b,dif_pos ⟨hs,hc⟩]
  exact (b_exists hs hc).choose_spec.2

theorem b_unique (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (hy : 0<y)
    (h : (∫ t in Ioc 0 y, w n s t) = (1+c)*FG.J n s 0/2) : b n s c=y :=
  (massTo_strict n s).injOn (b_pos hs hc).le hy.le ((b_mass hs hc).trans h.symm)

theorem b_zero (hs : 0<1+(n:ℝ)*s) : b n s 0=cut n s :=
  b_unique hs ⟨neg_one_lt_zero,zero_lt_one⟩ (cut_spec hs).1
    (by simpa only [add_zero,one_mul] using (cut_spec hs).2.1)

theorem a_zero (hs : 0<1+(n:ℝ)*s) : a n s 0=median n s := by
  rw [a,b_zero hs,median]

end Planar.YH
