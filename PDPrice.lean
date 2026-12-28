import ODResult
import NAZero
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

def price (s u v : ℝ) (f g : Space 2 → ℝ) (y : ℝ) :=
  priceGap s u v (M f) (level f u) (level f v) g y

theorem common_area {A B : Set (Space 2)} (ha : IsCompact A) (hb : IsCompact B) :
    LD.cost volume A B = HG.delta A B := by
  have hl : Integrable (LD.bit (A \ B)) volume :=
    bit_int (ha.measurableSet.diff hb.measurableSet)
      (lt_of_le_of_lt (measure_mono diff_subset) ha.measure_lt_top)
  have hr : Integrable (LD.bit (B \ A)) volume :=
    bit_int (hb.measurableSet.diff ha.measurableSet)
      (lt_of_le_of_lt (measure_mono diff_subset) hb.measure_lt_top)
  unfold LD.cost HG.delta
  rw [←bit_mass (ha.measurableSet.diff hb.measurableSet),
    ←bit_mass (hb.measurableSet.diff ha.measurableSet),←integral_add hl hr]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h₁ : x∈A <;> by_cases h₂ : x∈B <;> simp [LD.bit,Set.indicator,h₁,h₂]

theorem reading (h : Roots 2 s u v) (hf : Law s (F j))
    (hk : 0<slopeF s u v (F j)) (hc : 0≤offsetF s u v (F j))
    (hy : 0<y) (ht : -clockShift s u v F r j<y)
    (hg : Matches s u v F P D l d r j g) :
    price s u v (F j) g y / rate s F j =
      Real.exp (-y)*secant s u v (F j) y^2*testCost s u v F P D l d j y := by
  have hw := hg.2.2.2.1 y ht
  have h₁ := pred_compact hf h.lo h.hi y
  have h₂ : IsCompact (HI.slice g (M (F j)) y) :=
    hg.1.compact_ge (mul_pos hf.M_eq.1 (Real.exp_pos _))
  have hp : 0<OD.factor s u v (F j) y :=
    mul_pos (scale_pos hf hk) (add_pos_of_pos_of_nonneg (T_pos s hy) hc)
  have he : secant s u v (F j) y^2 = M (F j)*OD.factor s u v (F j) y^2 := by
    unfold OD.factor
    change (slopeF s u v (F j)*(T s y+offsetF s u v (F j)))^2=_
    rw [mul_pow,mul_pow,←mul_assoc,scale_pow hf (by decide)]
  unfold prediction at h₁
  rw [testCost,←hw,common_area h₁ h₂,price,priceGap,he]
  generalize HG.delta _ _=q
  generalize rate s F j = d'
  generalize OD.factor s u v (F j) y = t at *
  rw [div_mul_eq_div_div,←mul_div_assoc,←mul_div_assoc]
  congr 1
  rw [eq_div_iff (pow_pos hp 2).ne']
  ring
end Planar.PD
