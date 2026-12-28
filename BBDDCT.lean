import BBDGauge
import VFDelta
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBD
open Dimension ND Ref
variable {n : ℕ} {s a B V C d : ℝ} {K : Set (Space n)} {z : Space n}
  {f : Space n → ℝ} {G : ℕ → Space n → ℝ} {W : ℕ → Set (Space n)}
  {p : ℕ → Space n} {D : ℕ → ℝ} {P Q : ℝ → ℝ}

def pos (s : ℝ) (f : Space n → ℝ) (K : Set (Space n)) (z : Space n) (d y : ℝ) :=
  Real.exp (-y)*volume.real (level f y \ BL.shell K z (T s y+d))/d

def neg (s : ℝ) (f : Space n → ℝ) (K : Set (Space n)) (z : Space n) (d y : ℝ) :=
  Real.exp (-y)*volume.real (BL.shell K z (T s y+d) \ level f y)/d

theorem pos_nonneg (s : ℝ) (f : Space n → ℝ) (K : Set (Space n)) (z : Space n)
    (hd : 0<d) (y : ℝ) : 0≤pos s f K z d y :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg) hd.le

theorem neg_nonneg (s : ℝ) (f : Space n → ℝ) (K : Set (Space n)) (z : Space n)
    (hd : 0<d) (y : ℝ) : 0≤neg s f K z d y :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg) hd.le

theorem majorant (hs : 0<1+(n:ℝ)*s) (C : ℝ) :
    IntegrableOn (fun y => C*Real.exp (-y)*(T s y+1)^n) (Ioi 0) := by
  have h := (BP.moment_int (BP.high_arc s zero_le_one)
    hs (by decide : 0≤2)).const_mul C
  simpa only [pow_zero,mul_one,BP.high,mul_assoc] using h

theorem converge {R : ℕ → ℝ → ℝ} (hs : 0<1+(n:ℝ)*s)
    (hi : ∀ᶠ j in atTop, IntegrableOn (R j) (Ioi 0))
    (h₀ : ∀ j y, 0≤R j y)
    (hp : ∀ y>0, Tendsto (fun j => R j y) atTop (𝓝 (P y)))
    (hb : ∀ᶠ j in atTop, ∀ y>0, R j y ≤ C*Real.exp (-y)*(T s y+1)^n)
    (hP : (∫ y in Ioi 0, P y)=B) :
    Tendsto (fun j => ∫ y in Ioi 0, R j y) atTop (𝓝 B) := by
  rw [←hP]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => C*Real.exp (-y)*(T s y+1)^n)
    (hi.mono fun _ hj => hj.aestronglyMeasurable) ?_ (majorant hs C) ?_
  · filter_upwards [hb] with j hj
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (h₀ _ _)]
    exact hj y hy
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact hp y hy

end Planar.BBD

