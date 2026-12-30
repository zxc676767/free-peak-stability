import Z8JFrame
noncomputable section
open Real Set
namespace Planar.Z8J
set_option maxHeartbeats 1600000
variable {x p P k K u U T B F v R d : ℚ} {w : Data} {e : ℕ} {phi : ℚ → ℚ → Bool}

open Z8D Z8G

theorem pos_sound
    (hphi : ∀ {x F : ℚ}, phi x F = true → (F:ℝ) ≤ QC.Phi x)
    (h : posOK phi p P k K w = true) : posLeaf p P k K := by
  simp only [posOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hf,hv⟩,hs,hs'⟩,hF⟩,ht⟩ := h
  refine ⟨w.T,w.B,w.d,w.v,w.s,w.F,frame_sound hf,posLimit_sound hv,
    by exact_mod_cast hs,?_,?_,margin_sound ht⟩
  · apply le_of_sq_le_sq _ (stretch_pos _).le
    rw [stretch_sq]
    exact_mod_cast hs'
  simpa only [Rat.cast_add,Rat.cast_mul] using hphi hF

theorem neg_sound
    (hphi : ∀ {x F : ℚ}, phi x F = true → (F:ℝ) ≤ QC.Phi x)
    (h : negOK phi p P k K u U w = true) : negLeaf p P k K u U := by
  simp only [negOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hv⟩,hh⟩ := h
  refine ⟨w.T,w.B,w.d,w.v,frame_sound hf,negLimit_sound hv,?_⟩
  rcases hh with h₁|⟨⟨⟨hs,hs'⟩,hF⟩,ht⟩
  · left;exact_mod_cast h₁
  right
  refine ⟨negCap p w.T w.B u,w.s,w.F,negCap_sound,?_,?_,margin_sound ht⟩
  · apply le_of_sq_le_sq _ (by exact_mod_cast hs)
    rw [stretch_sq]
    exact_mod_cast hs'
  simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_min] using hphi hF

#print axioms pos_sound
#print axioms neg_sound
end Planar.Z8J
