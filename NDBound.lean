import NDWidth

/-! Transport of the Brunn–Minkowski statement between linear coordinates
that preserve volume, including the one-dimensional base case. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace E] [MeasureSpace F]
  [BorelSpace F]

def Bound (n : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] : Prop :=
  ∀ {A B C : Set X}, IsCompact A → IsCompact B → IsCompact C →
    Convex ℝ A → Convex ℝ B → Convex ℝ C →
    0 < volume.real A → 0 < volume.real B →
    ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a+b=1 →
    (∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) →
      a * (volume.real A)^(1/(n:ℝ)) + b * (volume.real B)^(1/(n:ℝ)) ≤
      (volume.real C)^(1/(n:ℝ))

theorem base : Bound 1 ℝ := by
  intro A B C ha hb hc _ _ vc pa pb a b ea eb _ hm
  simpa only [Nat.cast_one,div_one,Real.rpow_one] using line_bm ha hb hc vc pa pb ea eb hm

theorem pull {n : ℕ} (e : E ≃L[ℝ] F) (he : MeasurePreserving e volume volume)
    (h : Bound n E) : Bound n F := by
  intro A B C ha hb hc va vb vc pa pb a b ea eb hab hm
  have hv (S : Set F) (hS : IsCompact S) : volume.real (e ⁻¹' S) = volume.real S :=
    congrArg ENNReal.toReal (he.measure_preimage hS.measurableSet.nullMeasurableSet)
  rw [← hv A ha,← hv B hb,← hv C hc]
  rw [← hv A ha] at pa
  rw [← hv B hb] at pb
  apply h (e.toHomeomorph.isCompact_preimage.mpr ha)
    (e.toHomeomorph.isCompact_preimage.mpr hb) (e.toHomeomorph.isCompact_preimage.mpr hc)
    (va.linear_preimage e.toLinearEquiv.toLinearMap)
    (vb.linear_preimage e.toLinearEquiv.toLinearMap)
    (vc.linear_preimage e.toLinearEquiv.toLinearMap) pa pb ea eb hab
  intro x hx y hy
  change e (a • x + b • y) ∈ C
  rw [map_add,map_smul,map_smul]
  exact hm _ hx _ hy

end Planar.ND