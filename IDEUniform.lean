import IDEInterval
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IDE
open Ref YH ICZ
variable {n : ℕ} {s c d r h u v t b e P Q Z : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R B V : Ω → ℝ} {C : Set Ω}

theorem uniform (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ l>0, ∃ u>0, ∀ P Q Z : ℝ, 0≤P → 0≤Q → 0≤Z →
      Z*l ≤ score n s P Q Z-YJ.score n s P (Q+Z) ∧
        score n s P Q Z-YJ.score n s P (Q+Z) ≤ Z*u := by
  obtain ⟨l,hl,u,hu,hh⟩ := limits hn hs
  refine ⟨l,hl,u,hu,?_⟩
  intro P Q Z hP hQ hZ
  have ht := add_nonneg hQ hZ
  obtain ⟨c,hc,he,h₁,_⟩ := hh P (Q+Z) 0 hP ht le_rfl
  obtain ⟨d,hd,hf,_,h₂⟩ := hh P Q Z hP hQ hZ
  rw [←base]
  constructor
  · rw [he]
    have hg := le_score hn hs hP hQ hZ hc
    unfold extra at h₁
    unfold payoff at hg ⊢
    linarith only [hg,mul_le_mul_of_nonneg_left h₁ hZ]
  · rw [hf]
    have hg := le_score hn hs hP ht le_rfl hd
    unfold extra at h₂
    unfold payoff at hg ⊢
    linarith only [hg,mul_le_mul_of_nonneg_left h₂ hZ]


theorem vanishing (hn : 1<n) (hs : 0<1+(n:ℝ)*s) {A B W : ℕ → ℝ}
    (hA : ∀ i, 0≤A i) (hB : ∀ i, 0≤B i) (hW : ∀ i, 0≤W i) :
    Tendsto (fun i => score n s (A i) (B i) (W i)-YJ.score n s (A i) (B i+W i))
      atTop (𝓝 0) ↔ Tendsto W atTop (𝓝 0) := by
  obtain ⟨l,hl,u,hu,hh⟩ := uniform hn hs
  have h i := hh _ _ _ (hA i) (hB i) (hW i)
  constructor
  · intro ht
    have he := ht.div_const l
    rw [zero_div] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he hW
      (fun i => (le_div_iff₀ hl).mpr (h i).1)
  · intro ht
    have he := ht.mul_const u
    rw [zero_mul] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun i => (mul_nonneg (hW i) hl.le).trans (h i).1) (fun i => (h i).2)
end Planar.IDE