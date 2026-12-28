import PCJoint
import PCResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension NI ND NP NJ OQ ON Ref OR OX
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {s E u v τ η : ℝ} {g : Dir (m+2) → ℝ} {δ : ℕ → ℝ}
  {R : ℕ → Trial m} {F : Space (m+2) → ℝ}



/-- Realize the relaxed coefficient and observed velocity by true densities
while retaining a positive first-order distance from every gauge. -/
theorem joint_distance {d : ℕ → ℝ} (h : OP.Aligned K S T H δ g)
    (hi : Nonaffine K g) (hη : ∀ j, d j∈Ioo (0:ℝ) 1) (h₀ : Tendsto d atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s) {L : ℕ → ℝ} (hL : ∀ j, 0<L j) :
    ∃ (R : ℕ → Trial m) (τ : ℕ → ℝ) (G : ℕ → Space (m+2) → ℝ),
      Recovery K 0 2 g (relaxed K g) d R ∧
      (∀ j, τ j∈Ioo (0:ℝ) (L j)) ∧ Tendsto τ atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0,
        level (G j) y = Ref.T s y • OQ.mid (R j).A (R j).B +
          τ j • ((2:ℝ) • (R j).B)) ∧
      Tendsto (fun j => Q (OQ.mid (R j).A (R j).B) (R j).A (R j).B/(d j)^2)
        atTop (𝓝 (relaxed K g)) ∧
      Tendsto (fun j => V.errorV s (G j)/(τ j*d j)^2) atTop (𝓝 (relaxed K g)) ∧
      (∃ c>0, ∃ b>0, ∀ᶠ j in atTop,
        c*(τ j*d j)≤FP.dist s (G j) ∧
        b*Real.sqrt (V.errorV s (G j))≤FP.dist s (G j)) ∧
      ∀ a b t : ℕ → ℝ, (∀ j, 0<a j) → (∀ j, a j<b j) → (∀ j, t j∈Ioo (0:ℝ) 1) →
        Tendsto (fun j => error 2 (ON.segment (R j).A (R j).B (t j))
          (sectionAt s (τ j) (b j) (G j)) (sectionAt s (τ j) (a j) (G j)) 0
          (τ j*OX.separation s (τ j) (a j) (b j)*d j) g) atTop (𝓝 0) := by
  obtain ⟨R,l,G,hR,hl,hl',hG,hq,hv,ht⟩ := OX.joint h hη h₀ hs hL
  obtain ⟨c,hc,hc'⟩ := recovery_distance h.body h.center (good_two h.square) hi
    hR (fun j => (hη j).1) h₀ (fun j => (hl j).1) hl' hs hG
  let C := |relaxed K g|+1
  have hC : 0<C := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hE : relaxed K g<C := (le_abs_self _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  refine ⟨R,l,G,hR,hl,hl',hG,hq,hv,⟨c,hc,c/Real.sqrt C,by positivity,?_⟩,ht⟩
  filter_upwards [hc',hv.eventually_lt_const hE] with j hj he
  have hp := mul_pos (hl j).1 (hη j).1
  have hb := (div_lt_iff₀ (pow_pos hp 2)).mp he
  refine ⟨hj,le_trans ?_ hj⟩
  calc
    _ ≤ c/Real.sqrt C * Real.sqrt (C*(l j*d j)^2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb.le) (by positivity)
    _ = _ := by rw [Real.sqrt_mul hC.le,Real.sqrt_sq hp.le,←mul_assoc,
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr hC).ne']

end Planar.PC