import PDPrice
import OTSharp
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PD
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {s u v y c C r : ℝ} {f g : Space 2 → ℝ} {e : planeMap}
  {F G : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}
  {P : ℕ → Space 2} {D : ℕ → Set (Space 2)} {l d : ℕ → ℝ}
  {L : ℝ → ℝ} {j : ℕ}

def envelope (s C y : ℝ) := Real.exp (-y)*(C*(1+T s y)^2)

def weighted (s : ℝ) (L : ℝ → ℝ) (y : ℝ) := Real.exp (-y)*T s y^2*L y

def term (s u v : ℝ) (F G : ℕ → Space 2 → ℝ) (j : ℕ) (y : ℝ) :=
  price s u v (F j) (G j) y / rate s F j

def Dominated (s u v : ℝ) (F G : ℕ → Space 2 → ℝ) (r C : ℝ) :=
  ∀ᶠ j in atTop, ∀ y : ℝ, 0<y → y≠ -clockShift s u v F r j →
    M (F j)/rate s F j * HG.delta (family s u v (level (F j) u) (level (F j) v) y)
      (HI.slice (G j) (M (F j)) y) ≤ C*(1+T s y)^2

theorem envelope_int (hs : 0<1+((2:ℕ):ℝ)*s) (C : ℝ) :
    IntegrableOn (envelope s C) (Ioi 0) := by
  have hi (n : ℕ) (h : 0<1+(n:ℝ)*s) :
      IntegrableOn (fun y => Real.exp (-y)*T s y^n) (Ioi 0) := by
    simpa only [pow_zero,mul_one] using BP.ref_int h (by decide : 0≤2)
  have ha := hi 0 (by norm_num)
  have hb := hi 1 (by push_cast at hs ⊢; linarith)
  have hc := hi 2 hs
  refine (((ha.add (hb.const_mul 2)).add hc).const_mul C).congr ?_
  filter_upwards with y
  simp only [Pi.add_apply,pow_zero,pow_one,envelope]
  ring

theorem pointwise (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) (ht : Tendsto (clockShift s u v F r) atTop (𝓝 0))
    (hg : ∀ᶠ j in atTop, Matches s u v F P D l d r j (G j))
    (hl : Samples (testCost s u v F P D l d) L) (hy : 0<y) :
    Tendsto (fun j => term s u v F G j y) atTop (𝓝 ((target 2 s)^2*weighted s L y)) := by
  have hp := hl id strictMono_id (fun _ => y) y hy tendsto_const_nhds
  have hu := (slope_limit (by decide) hs h).mul
    ((offset_limit (by decide) hs h).const_add (T s y))
  rw [add_zero] at hu
  have hv : Tendsto (fun j => secant s u v (F j) y) atTop (𝓝 (target 2 s*T s y)) :=
    hu.comp hf
  have hw := ((hv.pow 2).const_mul (Real.exp (-y))).mul hp
  rw [show Real.exp (-y)*(target 2 s*T s y)^2*L y=(target 2 s)^2*weighted s L y by
    unfold weighted; ring] at hw
  have hτ := ht.neg
  rw [neg_zero] at hτ
  refine hw.congr' ?_
  filter_upwards [hg,hf.eventually (near_data 2 s),hf.eventually (near_cross (by decide) hs h),
    hτ.eventually_lt_const hy] with j hj hj' hq hr
  exact (reading h hj'.1 hq.1 hq.2.1 hy hr hj).symm

theorem term_bound (hh : Law s (F j)) (hd : 0<rate s F j)
    (hb : M (F j)/rate s F j * HG.delta (family s u v (level (F j) u) (level (F j) v) y)
      (HI.slice (G j) (M (F j)) y) ≤ C*(1+T s y)^2) :
    ‖term s u v F G j y‖ ≤ envelope s C y := by
  have hp := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-y)).le
  rw [term,price,priceGap,Real.norm_eq_abs,abs_of_nonneg (div_nonneg
    (mul_nonneg (HG.delta_nn ..) (mul_pos hh.M_eq.1 (Real.exp_pos _)).le) hd.le)]
  exact le_trans (le_of_eq (by ring)) hp
end Planar.PD
