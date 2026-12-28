import OPMass
import NICone
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IBF
open Dimension NP NJ KY LD
variable {n : ℕ} {A B K : Set (Space n)} {p x y : Space n}
  {a b t u : ℝ} {ℓ : Dual n} {ω : Dir n}

def along (A : Set (Space n)) (p x : Space n) : Set ℝ :=
  {t | x+t • p ∈ A}

theorem along_meas (hA : MeasurableSet A) (p x : Space n) : MeasurableSet (along A p x) :=
  hA.preimage (show Continuous (fun t : ℝ => x+t • p) by fun_prop).measurable

def blade (ℓ : Dual n) : Set (Space n) := {x | ℓ x∈Icc 0 1}

private theorem blade_meas (ℓ : Dual n) : MeasurableSet (blade ℓ) :=
  measurableSet_Icc.preimage ℓ.continuous.measurable

private theorem line_meas (hA : MeasurableSet A) (p : Space n) (ℓ : Dual n) :
    Measurable (Function.uncurry (fun x (t : ℝ) => (blade ℓ).indicator (1 : Space n → ℝ≥0∞) x *
       A.indicator (1 : Space n → ℝ≥0∞) (x+t • p))) := by
  have h₀ : Measurable (1 : Space n → ℝ≥0∞) := measurable_const
  exact ((h₀.indicator (blade_meas ℓ)).comp measurable_fst).mul
    ((h₀.indicator hA).comp (show Continuous (fun z : Space n × ℝ =>
      z.1 + z.2 • p) by fun_prop).measurable)

private theorem line_shift (hA : MeasurableSet A) (p : Space n) (ℓ : Dual n) :
    Measurable (Function.uncurry (fun x (t : ℝ) => (blade ℓ).indicator (1 : Space n → ℝ≥0∞)
      (x-t • p) * A.indicator (1 : Space n → ℝ≥0∞) x)) := by
  have h₀ : Measurable (1 : Space n → ℝ≥0∞) := measurable_const
  exact ((h₀.indicator (blade_meas ℓ)).comp (show Continuous
    (fun z : Space n × ℝ => z.1-z.2 • p) by fun_prop).measurable).mul
      ((h₀.indicator hA).comp measurable_fst)


private theorem line_inner (A : Set (Space n)) (hp : ℓ p=1) (x : Space n) :
    (∫⁻ t : ℝ, (blade ℓ).indicator (1 : Space n → ℝ≥0∞) (x-t • p) *
      A.indicator (1 : Space n → ℝ≥0∞) x) = A.indicator 1 x := by
  let I := Icc (ℓ x-1) (ℓ x)
  have h : MeasurableSet I := measurableSet_Icc
  have ht (t : ℝ) : x-t • p ∈ blade ℓ ↔ t ∈ I := by
    simp only [blade, mem_setOf_eq, map_sub, map_smul, smul_eq_mul, hp, mul_one, I, mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  trans ∫⁻ t : ℝ, I.indicator (fun _ => A.indicator (1 : Space n → ℝ≥0∞) x) t
  · apply lintegral_congr
    intro t
    by_cases h' : t ∈ I <;> simp [indicator, ht, h']
  rw [lintegral_indicator_const h, show volume I = 1 by
    rw [show I = Icc (ℓ x-1) (ℓ x) from rfl, Real.volume_Icc]
    simp [sub_sub_cancel], mul_one]

theorem line_mass (hA : MeasurableSet A) (hp : ℓ p=1) :
    (∫⁻ x, (blade ℓ).indicator (1 : Space n → ℝ≥0∞) x * volume (along A p x)) = volume A := by
  trans ∫⁻ x, ∫⁻ t : ℝ, (blade ℓ).indicator (1 : Space n → ℝ≥0∞) x *
    A.indicator (1 : Space n → ℝ≥0∞) (x+t • p)
  · apply lintegral_congr
    intro x
    rw [← lintegral_indicator_one (along_meas hA p x),
      ← lintegral_const_mul _ ((show Measurable (1 : ℝ → ℝ≥0∞) from
        measurable_const).indicator (along_meas hA p x))]
    rfl
  rw [lintegral_lintegral_swap (line_meas hA p ℓ).aemeasurable]
  trans ∫⁻ t : ℝ, ∫⁻ x, (blade ℓ).indicator (1 : Space n → ℝ≥0∞) (x-t • p) *
    A.indicator (1 : Space n → ℝ≥0∞) x
  · apply lintegral_congr
    intro t
    rw [← lintegral_add_right_eq_self (fun x => (blade ℓ).indicator
      (1 : Space n → ℝ≥0∞) (x-t • p) * A.indicator (1 : Space n → ℝ≥0∞) x) (t • p)]
    simp only [add_sub_cancel_right]
  rw [← lintegral_lintegral_swap (line_shift hA p ℓ).aemeasurable,
      ← lintegral_indicator_one hA]
  exact lintegral_congr (line_inner A hp)

/-- A line-preserving displacement, measured with respect to parallel lines in direction p. -/
def move (p : Space n) (f : Space n → ℝ) (x : Space n) := x + f x • p

theorem along_move (A : Set (Space n)) (p x : Space n) (f : Space n → ℝ) :
    along (move p f '' A) p x = (fun t : ℝ => t + f (x+t • p)) '' along A p x := by
  ext s
  constructor
  · rintro ⟨y, hy, he⟩
    have he' : x + (s - f y) • p = y := by
      rw [sub_smul, ← add_sub_assoc, ← he, move, add_sub_cancel_right]
    refine ⟨s - f y, show x + (s - f y) • p ∈ A by rw [he']; exact hy, ?_⟩
    simp only [he', sub_add_cancel]
  rintro ⟨t,ht,rfl⟩
  exact ⟨_, ht, by rw [move, add_smul, add_assoc]⟩

theorem affine_measure (A : Set ℝ) (b : ℝ) (ha : 0 ≤ a) :
    volume ((fun t : ℝ => a*t+b) '' A) = ENNReal.ofReal a * volume A := by
  have h : ((fun t : ℝ => a*t+b) '' A) = (fun t => t + (-b)) ⁻¹' (a • A) := by
    ext s
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ht,by simp [smul_eq_mul]⟩
    rintro ⟨t,ht,h⟩
    change a*t = s + -b at h
    exact ⟨t,ht,by simp [h]⟩
  rw [h, measure_preimage_add_right, Measure.addHaar_smul_of_nonneg _ ha]
  simp

theorem affine_along {f : Space n → ℝ}
    (ha : 0 ≤ a) (hf : ∀ y ∈ A, ∀ t : ℝ, y+t • p ∈ A → f (y+t • p)=f y+(a-1)*t)
    (x : Space n) :
    volume (along (move p f '' A) p x) = ENNReal.ofReal a * volume (along A p x) := by
  rw [along_move]
  rcases (along A p x).eq_empty_or_nonempty with he | ⟨u,hu⟩
  · simp [he]
  let b := f (x+u • p) - (a-1)*u
  rw [← affine_measure (along A p x) b ha]
  congr 1
  apply Set.image_congr
  intro t ht
  have he : x + u • p + (t-u) • p = x+t • p := by
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have h := hf (x+u • p) hu (t-u) (by rw [he]; exact ht)
  rw [he] at h
  rw [h]
  dsimp [b]
  ring

theorem move_mass {f : Space n → ℝ} (hp : ℓ p=1) (ha : 0 ≤ a)
    (hA : MeasurableSet A) (hB : MeasurableSet (move p f '' A))
    (hf : ∀ y ∈ A, ∀ t : ℝ, y+t • p ∈ A → f (y+t • p)=f y+(a-1)*t) :
    volume (move p f '' A) = ENNReal.ofReal a * volume A := by
  rw [← line_mass hB hp, ← line_mass hA hp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [affine_along ha hf, mul_left_comm]

end Planar.IBF
