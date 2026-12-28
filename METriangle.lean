import CXNoise

/-! Adding the independent rate-one exponential acts on each finite
list of ordinary moments by a lower triangular matrix with diagonal one. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {R S D w : ℝ → ℝ} {s x y : ℝ} {q : ℕ → ℝ}
  {m n j k : ℕ}

open CX
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ}

def raw (μ : Measure Ω) (X : Ω → ℝ) (k : ℕ) := ∫ x, X x ^ k ∂μ

theorem lift_formula (hi : ∀ i ≤ k, Integrable (fun x => X x ^ i) μ) :
    Integrable (fun z => Z X z ^ k) (μ.prod noise) ∧
    raw (μ.prod noise) (Z X) k =
      (∑ i ∈ Finset.range k, raw μ X i * ((k-i).factorial:ℝ) * (k.choose i:ℝ)) + raw μ X k := by
  let f := fun i (z : Ω × ℝ) => X z.1 ^ i * z.2 ^ (k-i) * (k.choose i:ℝ)
  have he : (fun z => Z X z ^ k) = fun z => ∑ i ∈ Finset.range (k+1), f i z := by
    funext z; exact add_pow (X z.1) z.2 k
  have hf (i : ℕ) (hi' : i ∈ Finset.range (k+1)) :
      Integrable (f i) (μ.prod noise) :=
    ((hi i (Nat.le_of_lt_succ (Finset.mem_range.mp hi'))).mul_prod
      (noise_int_nat (k-i))).mul_const _
  have h₀ (i : ℕ) : (∫ z, f i z ∂μ.prod noise) =
      raw μ X i * ((k-i).factorial:ℝ) * (k.choose i:ℝ) := by
    unfold f
    rw [integral_mul_const,integral_prod_mul (fun x => X x ^ i)
      (fun t : ℝ => t^(k-i)),noise_nat]
    rfl
  rw [raw,he]
  refine ⟨integrable_finset_sum _ hf,?_⟩
  rw [integral_finset_sum _ hf]
  simp_rw [h₀]
  rw [Finset.sum_range_succ]
  simp

theorem raw_iff (hi : ∀ i ≤ k, Integrable (fun x => X x ^ i) μ)
    (hj : ∀ i ≤ k, Integrable (fun y => Y y ^ i) ν) :
    (∀ i ≤ k, raw μ X i = raw ν Y i) ↔
      ∀ i ≤ k, raw (μ.prod noise) (Z X) i = raw (ν.prod noise) (Z Y) i := by
  have he (i) (h : i ≤ k) :
      raw (μ.prod noise) (Z X) i =
        (∑ j ∈ Finset.range i,raw μ X j * ((i-j).factorial:ℝ) * (i.choose j:ℝ)) + raw μ X i :=
    (lift_formula (fun j hj' => hi j (hj'.trans h))).2
  have hf (i) (h : i ≤ k) :
      raw (ν.prod noise) (Z Y) i =
        (∑ j ∈ Finset.range i,raw ν Y j * ((i-j).factorial:ℝ) * (i.choose j:ℝ)) + raw ν Y i :=
    (lift_formula (fun j hj' => hj j (hj'.trans h))).2
  constructor
  · intro hh i h
    rw [he i h,hf i h,hh i h]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj'
    rw [hh j ((Finset.mem_range.mp hj').le.trans h)]
  intro hh i h
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hl := hh i h
    rw [he i h,hf i h] at hl
    have h₀ : (∑ j ∈ Finset.range i,raw μ X j * ((i-j).factorial:ℝ) * (i.choose j:ℝ)) =
        ∑ j ∈ Finset.range i,raw ν Y j * ((i-j).factorial:ℝ) * (i.choose j:ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj'
      have hv := Finset.mem_range.mp hj'
      rw [ih j hv (hv.le.trans h)]
    rwa [h₀,add_right_inj] at hl

end Planar.MT
