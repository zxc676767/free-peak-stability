import NCBudget
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NC
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

variable {F : ℕ → Space n → ℝ} {ε : ℕ → ℝ}

def widened (s u v ε : ℝ) (f : Space n → ℝ) :=
  ε + |slack s u v f + V.errorV s (recon s u v f) - V.errorV s f|

theorem widen (s u v : ℝ) {ε : ℝ} (hp : 0<ε) (he : V.errorV s f ≤ ε) :
    0<widened s u v ε f ∧ V.errorV s (recon s u v f) ≤ widened s u v ε f := by
  unfold widened
  exact ⟨by positivity,by linarith only [he,slack_nn s u v f,le_abs_self (slack s u v f + V.errorV s (recon s u v f) - V.errorV s f)]⟩

theorem budget_ratios (hn : 2≤n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : ∀ j, Law s (F j)) (hε : ∀ j, 0<ε j) (ht : Tendsto ε atTop (𝓝 0))
    (hb : ∀ j, V.errorV s (F j) ≤ ε j)
    (h₁ : Tendsto (fun j => V.errorV s (F j)/ε j) atTop (𝓝 1)) :
    let T := fun j => widened s u v (ε j) (F j)
    Tendsto T atTop (𝓝 0) ∧ Tendsto (fun j => T j/ε j) atTop (𝓝 1) ∧
    (Tendsto (fun j => V.errorV s (recon s u v (F j))/T j) atTop (𝓝 1) ↔
      Tendsto (fun j => slack s u v (F j)/ε j) atTop (𝓝 0)) := by
  let T := fun j => widened s u v (ε j) (F j)
  let E := fun j => V.errorV s (recon s u v (F j))
  let S := fun j => slack s u v (F j)
  let R := fun j => S j + E j - V.errorV s (F j)
  have hF := near_sequence hn hs hf hε ht hb h₁
  have hr : Tendsto (fun j => R j/ε j) atTop (𝓝 0) := by
    have hL := ((exact_energy (by omega) hs h).tendsto_div_nhds_zero.comp hF).mul h₁
    rw [zero_mul] at hL
    apply hL.congr'
    filter_upwards [hF.eventually (near_data n s)] with j hj
    change R j / V.errorV s (F j) * (V.errorV s (F j)/ε j) = _
    rw [← mul_div_assoc,div_mul_cancel₀ _ hj.2.ne']

  have hT : Tendsto (fun j => T j/ε j) atTop (𝓝 1) := by
    have hl := hr.abs.const_add 1
    rw [abs_zero,add_zero] at hl
    refine hl.congr fun j => ?_
    change 1+|R j/ε j| = (ε j+|R j|)/ε j
    rw [add_div,div_self (hε j).ne',abs_div,abs_of_pos (hε j)]
  have hT' : Tendsto T atTop (𝓝 0) := by
    have hl := hT.mul ht
    rw [mul_zero] at hl
    exact hl.congr fun j => div_mul_cancel₀ _ (hε j).ne'
  have hsum : Tendsto (fun j => S j/ε j + E j/ε j) atTop (𝓝 1) := by
    have hl := hr.add h₁
    rw [zero_add] at hl
    refine hl.congr fun j => ?_
    simp only [R,sub_div,add_div,sub_add_cancel]
  refine ⟨hT',hT,?_⟩
  constructor
  · intro hp
    have hl := hp.mul hT
    rw [mul_one] at hl
    have ha : Tendsto (fun j => E j/ε j) atTop (𝓝 1) := by
      refine hl.congr fun j => ?_
      change E j/T j * (T j/ε j) = _
      rw [← mul_div_assoc,div_mul_cancel₀ _ (widen s u v (hε j) (hb j)).1.ne']
    have hf' := hsum.sub ha
    rw [sub_self] at hf'
    exact hf'.congr fun _ => add_sub_cancel_right _ _
  intro hp
  have hl := (hsum.sub hp).div hT one_ne_zero
  rw [sub_zero,div_one] at hl
  refine hl.congr fun j => ?_
  change (S j/ε j + E j/ε j - S j/ε j)/(T j/ε j) = _
  rw [add_sub_cancel_left,div_div_div_cancel_right₀ (hε j).ne']
end Planar.NC
