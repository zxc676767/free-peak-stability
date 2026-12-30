import Z8LIntegral
import Z8CJoin
noncomputable section
open MeasureTheory Filter Set
namespace Planar.Z8L
open QC Z8E
set_option maxHeartbeats 900000

variable {x y t r k d m a b w : ℝ} {n : ℕ}

open ND Dimension
variable {f : Space n → ℝ}

/-- A common pair of measures for the two signs and every threshold.
The probability ν is an ordered coupling of the normalized reflected
correction. The finite measure ρ couples the two parts of the original
covariance measure and has their common mass. -/
structure Pairing (f : Space n → ℝ) (b w m : ℝ)
    (Q : Measure ℝ) (ν ρ : Measure (ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure Q
  sq : Integrable (fun s => s^2) Q
  moment : (∫ s, s^2 ∂Q) = b+2*w^2
  reflected : IsProbabilityMeasure ν
  order : ∀ᵐ z ∂ν, z.1 ≤ z.2
  primitive : Primitive Q ν m
  finite : IsFiniteMeasure ρ
  pair : Ordered ρ Prod.fst Prod.snd (1-b)
  original : ∀ t : ℝ, test (sampling f) (scaled f b) t =
    directed ρ Prod.fst Prod.snd t + w*(m*∫ z, gain t z ∂ν)
  reversed : ∀ t : ℝ, test (sampling f) (fun z => -scaled f b z) t =
    directed ρ (fun z => -z.2) (fun z => -z.1) t +
      w*(m*∫ z, Z8E.slope t z.2-Z8E.slope t z.1 ∂ν)

variable {Q : Measure ℝ} {ν ρ : Measure (ℝ × ℝ)}

theorem Pairing.forward (h : Pairing f b w m Q ν ρ) (hf : Law 0 f)
    (hb : 0 < b) (hw : 0 ≤ w) (hm : 0 ≤ m) (t : ℝ) :
    Forward b w m (t*Real.sqrt b) (QC.cdf f t-QC.Phi t) := by
  letI := h.prob
  letI := h.reflected
  letI := h.finite
  refine ⟨Q,m,_,h.prob,h.sq,h.moment,reg_int _ _,le_rfl,h.pair.covariance _,?_⟩
  rw [test_scaled hf hb,h.original]
  exact sub_le_sub_right (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (gain_bound h.primitive h.order hm _) hw)) le_rfl) _

theorem Pairing.reverse (h : Pairing f b w m Q ν ρ) (hf : Law 0 f)
    (hb : 0 < b) (t : ℝ) :
    Reverse b w m (-t*Real.sqrt b) (QC.Phi t-QC.cdf f t) := by
  letI := h.finite
  refine ⟨ν,_,h.reflected,h.order,h.pair.reflected_covariance _,?_⟩
  have he := test_reversed hf hb t
  rw [h.reversed] at he
  exact he

/-- The input to this reduction contains no numerical bound on a
Stein covariance, a derivative correction, or a CDF discrepancy. -/
def PairData : Prop := ∀ n : ℕ, 2 ≤ n → ∀ f : Space n → ℝ, Law 0 f →
    ∀ b w : ℝ, b = BL.variance f/n → w = 1/Real.sqrt n →
    25/36 ≤ b → b ≤ 1 → w < b →
    ∃ (m : ℝ) (C G Z : ℝ → ℝ) (Q : Measure ℝ) (ν ρ : Measure (ℝ × ℝ)),
      0 ≤ m ∧ Splits n (1-b) m C G Z ∧ Pairing f b w m Q ν ρ

theorem PairData.stein (h : PairData) : Z8C.SteinData := by
  intro n hn f hf b w hb hw hu hv hs
  obtain ⟨m,C,G,Z,Q,ν,ρ,hm,sp,hp⟩ := h n hn f hf b w hb hw hu hv hs
  have h₀ : 0 < b := by linarith
  exact ⟨m,C,G,Z,hm,sp,hp.forward hf h₀ (by rw [hw]; positivity) hm,hp.reverse hf h₀⟩

end Planar.Z8L