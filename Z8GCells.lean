import Z8GJoin

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8G
set_option maxHeartbeats 1600000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ} {p q a b c r h u v C k m t y L : ℝ}

local notation "I" => Ioi (0:ℝ)

open Z8D QC

/-- Six closed subintervals of length one sixth cover the unit interval. -/
theorem sixths {β : ℝ} (h₀ : 0 ≤ β) (h₁ : β ≤ 1) :
    ∃ i : Fin 6, (i.val:ℝ)/6 ≤ β ∧ β ≤ ((i.val:ℝ)+1)/6 := by
  rcases le_or_gt β (1/6) with h|h
  · exact ⟨⟨0,by decide⟩,by norm_num;linarith,by norm_num;linarith⟩
  rcases le_or_gt β (2/6) with g|g
  · exact ⟨⟨1,by decide⟩,by norm_num;linarith,by norm_num;linarith⟩
  rcases le_or_gt β (3/6) with f|f
  · exact ⟨⟨2,by decide⟩,by norm_num;linarith,by norm_num;linarith⟩
  rcases le_or_gt β (4/6) with e|e
  · exact ⟨⟨3,by decide⟩,by norm_num;linarith,by norm_num;linarith⟩
  rcases le_or_gt β (5/6) with d|d
  · exact ⟨⟨4,by decide⟩,by norm_num;linarith,by norm_num;linarith⟩
  exact ⟨⟨5,by decide⟩,by norm_num;linarith,by norm_num;linarith⟩

def branch (p q u : ℝ) (i : Fin 6) : Prop :=
  let l := (i.val:ℝ)/6
  let m := ((i.val:ℝ)+1)/6
  let h := (-Real.log q-p)/q
  h < m ∧ u^2 * denom p q m h l ≤ (m-h)^2

theorem negative_branch (hp : 0 < p) (hq : 0 < q) (he : p+q=1)
    (hC : 0 < C) (hu : 0 < u) (ha : q*(-Real.log q-p) ≤ a)
    (hb : b ∈ Ioc 0 (q^2)) (hy : C*u = b-a)
    (hv : lowerSpread p q a b (b/q^2) ≤ C^2) : ∃ i : Fin 6, branch p q u i := by
  have hq₂ : 0 < q^2 := by positivity
  obtain ⟨i,h₁,h₂⟩ := sixths (div_nonneg hb.1.le hq₂.le) ((div_le_one hq₂).mpr hb.2)
  have hh : 0 ≤ (-Real.log q-p)/q := div_nonneg
    (by linarith only [Real.log_le_sub_one_of_pos hq,he]) hq.le
  have hA : q^2*((-Real.log q-p)/q) ≤ a := by
    rw [show q^2*((-Real.log q-p)/q) = q*(-Real.log q-p) by field_simp;ring]
    exact ha
  refine ⟨i,lift_negative hp hq hh (by positivity) hu hC hb.1 hA hy
    (div_mul_cancel₀ b hq₂.ne').symm h₁ h₂ hv⟩

/-- Exact restrictions for the positive and negative interval checks.
The level parameter appears only through the branch inequalities. -/
def positive (p q C y k : ℝ) : Prop :=
  0 < p ∧ 0 < q ∧ p+q=1 ∧ 0 < C ∧ C^2 ≤ p^2+q^2 ∧
  k ∈ Icc 0 (5/6) ∧ p+C*k/stretch k ≤ 1 ∧ 0 ≤ y ∧
  (1 < -Real.log q → 1 ≤ y^2*(1+2*q/p*(-Real.log q/(-Real.log q-1))^2))

def negative (p q C u k : ℝ) : Prop :=
  0 < p ∧ p < 16/25 ∧ 0 < q ∧ p+q=1 ∧ 0 < C ∧ C^2 ≤ p^2+q^2 ∧
  k ∈ Icc 0 (5/6) ∧ p+C*k/stretch k ≤ 1 ∧ u ∈ Ioc 0 3 ∧
  -Real.log q < 1 ∧ C*u ≤ q*(1-(-Real.log q)) ∧ ∃ i : Fin 6, branch p q u i

def Valid : Prop :=
  (∀ {p q C y k : ℝ}, positive p q C y k →
    p+C*k/stretch k - Phi (k+y*stretch k) < bound k) ∧
  (∀ {p q C u k : ℝ}, negative p q C u k →
    p+C*k/stretch k - Phi (k+(-u)*stretch k) < bound k)

end Planar.Z8G
