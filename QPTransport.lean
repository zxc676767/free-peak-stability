import QPBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


structure Chart (μ : Measure X) (ν : Measure Y) (e : X ≃ᵐ Y) : Prop where
  source : MeasurePreserving e μ ν
  vol : MeasurePreserving e
  linear : ∀ (i j : ℝ) x y, e (i • x + j • y) = i • e x + j • e y

variable {e : X ≃ᵐ Y}

theorem Spec.pull (g : Spec ν G W w b) (h : Chart μ ν e)
    (he : ∀ x, e (F x) = G (e x)) : Spec μ F (W ∘ e) w b := by
  obtain ⟨p,c,hp,hp₀,hp₁,hp₂,hp₃⟩ := g.law
  have eq : F = e.symm ∘ (G ∘ e) := funext fun x => by simp [← he]
  refine ⟨eq.symm ▸ (e.symm.measurable.comp (g.meas.comp e.measurable)),
    g.moments.pull h.source,p ∘ e,c,hp.comp e.measurable,fun _ => hp₀ _,?_,?_,?_⟩
  · constructor
    · intro x hx y hy i j hi hj hij
      change 0 < p (e _)
      rw [h.linear]
      exact hp₁.1 hx hy hi hj hij
    · intro x hx y hy i j hi hj hij
      simp only [Function.comp_apply,h.linear]
      exact hp₁.2 hx hy hi hj hij
  · rw [eq,← Measure.map_map e.symm.measurable (g.meas.comp e.measurable),
      ← Measure.map_map g.meas e.measurable,h.source.map_eq,hp₂]
    ext s hs
    rw [Measure.map_apply e.symm.measurable hs,withDensity_apply _ (e.symm.measurable hs),
      withDensity_apply _ hs,← lintegral_indicator (e.symm.measurable hs),← lintegral_indicator hs]
    rw [← h.vol.lintegral_comp (hp.ennreal_ofReal.indicator (e.symm.measurable hs))]
    simp [indicator]
  · filter_upwards [h.source.quasiMeasurePreserving.ae hp₃] with x hx
    simp only [Function.comp_apply,he]
    exact hx

theorem Chart.trans {f : Y ≃ᵐ Z} (h : Chart μ ν e) (g : Chart ν ρ f) :
    Chart μ ρ (e.trans f) := by
  refine ⟨g.source.comp h.source,g.vol.comp h.vol,fun i j x y => ?_⟩
  change f (e _) = _
  rw [h.linear,g.linear]
  rfl

end Planar.QP
