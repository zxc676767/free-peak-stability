import Z8GCenter
import Z8GUpper
import Z8GLower
import Z8GFirst
import Z8DNegative

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8G
set_option maxHeartbeats 1600000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ} {p q a b c r h u v C k m t y L : ℝ}

local notation "I" => Ioi (0:ℝ)


theorem scaled_upper (hi : Integrable U μ) (hj : Integrable (fun x => U x^2) μ)
    (hp : 0 < p) (r : ℝ)
    (hc : ∀ z w : ℝ, 0 ≤ z → 0 ≤ w → p * tail μ U (z+w) ≤ tail μ U z * tail μ U w) :
    r^2 * square μ U ≤ 2 * (r*mass μ U)^2 / p := by
  refine (mul_le_mul_of_nonneg_left (square_upper hi hj hp hc) (sq_nonneg r)).trans_eq ?_
  ring

theorem lower_unscaled (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (ha : 0 ≤ a)
    (h : a^2*(1+(a/p^2)/3)/p + b^2*(1+(b/q^2)/3)/q ≤ C + (a-b)^2) :
    Z8D.lowerSpread p q a b (b/q^2) ≤ C := by
  have e : Z8D.lowerSpread p q a b (b/q^2) =
      a^2/p + b^2*(1+(b/q^2)/3)/q - (a-b)^2 := by
    unfold Z8D.lowerSpread
    field_simp
    rw [show q = 1-p by linarith]
    ring
  rw [e]
  have h₁ : a^2/p ≤ a^2*(1+(a/p^2)/3)/p := by
    apply div_le_div_of_nonneg_right _ hp.le
    exact le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (by positivity))
  linarith only [h,h₁]

/-- Joint moment reduction. The two exponential majorants give the first-moment
caps and a cubic correction in the variance lower estimate. Submultiplicativity
gives the variance upper estimate. -/
theorem both (hi : Integrable U μ) (hj : Integrable (fun x => U x^2) μ)
    (hp : 0 < p) (hq : 0 < q) (he : p+q=1) (hr : 0 < r)
    (ha : ∀ z : ℝ, 0 ≤ z → μ.real {x | z < t-U x} ≤ p*Real.exp (-r*z/p))
    (hb : ∀ z : ℝ, 0 ≤ z → μ.real {x | z < U x-t} ≤ q*Real.exp (-r*z/q))
    (hl : ∀ z : ℝ, 0 ≤ z → 1-q*Real.exp (r*z/q) ≤ μ.real {x | z < t-U x})
    (hc : ∀ z w : ℝ, 0 ≤ z → 0 ≤ w →
      p * μ.real {x | z+w < t-U x} ≤ μ.real {x | z < t-U x}*μ.real {x | w < t-U x})
    (hd : ∀ z w : ℝ, 0 ≤ z → 0 ≤ w →
      q * μ.real {x | z+w < U x-t} ≤ μ.real {x | z < U x-t}*μ.real {x | w < U x-t})
    (hp' : μ.real {x | 0 < t-U x}=p) (hq' : μ.real {x | 0 < U x-t}=q) :
    let A := r * mass μ (fun x => t-U x)
    let B := r * mass μ (fun x => U x-t)
    let Csq := r^2 * (∫ x, (U x - ∫ z, U z ∂μ)^2 ∂μ)
    A ∈ Ioc 0 (p^2) ∧ B ∈ Ioc 0 (q^2) ∧ q*(-Real.log q-p) ≤ A ∧
    r*(t- ∫ x,U x ∂μ) = A-B ∧ Csq ≤ Z8D.spread p q A B ∧
    Z8D.lowerSpread p q A B (B/q^2) ≤ Csq := by
  intro A B Csq
  let M := fun x => t-U x
  let N := fun x => U x-t
  have hM : Integrable M μ := (integrable_const _).sub hi
  have hN : Integrable N μ := hi.sub (integrable_const _)
  have hM₂ := square_left hi hj t
  have hN₂ := (Ref.square_center hi hj t).1
  have hA : 0 < A := mul_pos hr (mass_pos hM (hp.trans_eq hp'.symm))
  have hB : 0 < B := mul_pos hr (mass_pos hN (hq.trans_eq hq'.symm))
  have h₁ : q*(-Real.log q-p) ≤ A := by
    have h := mass_lower hM hq (by linarith) hr hl
    rwa [show 1-q=p by linarith] at h
  have h₂ : r*(t- ∫ x,U x ∂μ) = A-B := by
    rw [mass_difference hi t,mul_sub]
  have h₃ : r^2 * square μ M + r^2 * square μ N = Csq + (A-B)^2 := by
    unfold M N Csq
    rw [←mul_add,square_sum hi hj t,←h₂,mul_pow,mul_add]
  refine ⟨⟨hA,mass_upper hM hp hr ha⟩,⟨hB,mass_upper hN hq hr hb⟩,h₁,h₂,?_,?_⟩
  · have h : Csq + (A-B)^2 ≤ 2*A^2/p+2*B^2/q := by
      rw [←h₃]
      exact add_le_add (scaled_upper hM hM₂ hp r hc) (scaled_upper hN hN₂ hq r hd)
    exact le_sub_iff_add_le.mpr h
  apply lower_unscaled hp hq he hA.le
  rw [←h₃]
  exact add_le_add (square_lower hM hM₂ hp hr ha) (square_lower hN hN₂ hq hr hb)

end Planar.Z8G
