import KMDomain
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch

variable {G : E → ℝ} {e : E} {L r α : ℝ} {b u : E → ℝ} {S C : Set E}

theorem integrable_dilate (hG : Integrable G) (hr : 0 < r) :
    Integrable (fun x : E => G (r • x)) := hG.comp_smul hr.ne'

/-- Parameter exchange in a translation chart. -/
def exchange (e : E) (b : E → ℝ) (q : E × ℝ) : E × ℝ :=
  (q.1+(b q.1-q.2) • e,b q.1)

abbrev chartVolume := (volume : Measure E).prod (volume : Measure ℝ)

/-- The chart exchange is a composition of three triangular
measure-preserving maps. Differentiability of the intercept is unnecessary. -/
theorem exchange_preserving (hb : Continuous b)
    (he : ∀ x s, b (x+s • e) = b x-s) :
    MeasurePreserving (exchange e b) chartVolume chartVolume := by
  let A : E × ℝ → E × ℝ := fun p => (p.1,b p.1-p.2)
  let B : E × ℝ → E × ℝ := fun p => (p.1+p.2 • e,p.2)
  let D : E × ℝ → E × ℝ := fun p => (p.1,b p.1+p.2)
  have hA : MeasurePreserving A chartVolume chartVolume := by
    exact (MeasurePreserving.id (volume : Measure E)).skew_product
      (g:=fun x y => b x-y) (by unfold Function.uncurry; fun_prop)
      (Eventually.of_forall fun x =>
        ((measurePreserving_add_left volume (b x)).comp
          (Measure.measurePreserving_neg volume)).map_eq)
  have hB : MeasurePreserving B chartVolume chartVolume := by
    have h : MeasurePreserving (fun p : ℝ × E => (p.1,p.2+p.1 • e))
        ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
      (MeasurePreserving.id (volume : Measure ℝ)).skew_product
        (g:=fun s x => x+s • e) (by unfold Function.uncurry; fun_prop)
        (Eventually.of_forall fun s => (measurePreserving_add_right volume (s • e)).map_eq)
    exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)
  have hD : MeasurePreserving D chartVolume chartVolume :=
    (MeasurePreserving.id (volume : Measure E)).skew_product
      (g:=fun x y => b x+y) (by unfold Function.uncurry; fun_prop)
      (Eventually.of_forall fun x => (measurePreserving_add_left volume (b x)).map_eq)
  have h : exchange e b = D ∘ (B ∘ A) := by
    funext q
    simp [A,B,D,exchange,he]
  rw [h]
  exact hD.comp (hB.comp hA)

end Planar.JW.Patch

