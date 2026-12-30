import Z8JLog
noncomputable section
open Real Set
namespace Planar.Z8J
set_option maxHeartbeats 1600000
variable {x p P k K u U T B F v R d : ℚ} {w : Data} {e : ℕ} {phi : ℚ → ℚ → Bool}

open Z8D Z8G

theorem frame_sound (h : frameOK p P k K w = true) :
    Frame p P k K w.T w.B w.d := by
  simp only [frameOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  refine ⟨by exact_mod_cast h₂,by exact_mod_cast h₃,logOK_sound h₁,
    by exact_mod_cast h₄,by exact_mod_cast h₅,by exact_mod_cast h₆,?_⟩
  apply le_of_sq_le_sq _ (stretch_pos _).le
  rw [stretch_sq]
  exact_mod_cast h₇

theorem posLimit_sound (h : posLimitOK p T v = true) : posLimit p T v := by
  simp only [posLimitOK,decide_eq_true_eq] at h
  unfold posLimit
  exact_mod_cast h

theorem negLimit_sound (h : negLimitOK p T v = true) : negLimit p T v := by
  simp only [negLimitOK,decide_eq_true_eq] at h
  refine ⟨by exact_mod_cast h.1,?_⟩
  rcases h.2 with h₁|⟨hp,hh⟩
  · left;exact_mod_cast h₁
  right
  refine ⟨by exact_mod_cast hp,?_⟩
  intro i
  unfold denom
  have hi := hh i
  rw [← Rat.cast_lt (K:=ℝ),← Rat.cast_le (K:=ℝ)] at hi
  push_cast at hi
  exact hi

theorem margin_sound (h : marginOK P k K d R F = true) :
    min 1 ((P:ℝ)+(R:ℝ)*(K:ℝ)/(d:ℝ))-(F:ℝ) < bound k := by
  simp only [marginOK,decide_eq_true_eq] at h
  unfold bound
  rw [← Rat.cast_lt (K:=ℝ)] at h
  push_cast at h
  exact h

theorem negCap_sound :
    (negCap p T B u:ℝ) = (B:ℝ) ∨ (0 < (u:ℝ) ∧
      (negCap p T B u:ℝ) = min (B:ℝ) ((1-(p:ℝ))*max 0 (1-(T:ℝ))/(u:ℝ))) := by
  unfold negCap
  split
  · right
    constructor
    · exact_mod_cast (by assumption : (0:ℚ) < u)
    push_cast
    rfl
  left;rfl

end Planar.Z8J
