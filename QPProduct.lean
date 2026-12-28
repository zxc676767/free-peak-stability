import QPMoments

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


theorem Spec.prod [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SFinite (volume : Measure Y)]
    (h : Spec μ F U v a) (g : Spec ν G W w b) :
    Spec (μ.prod ν) (Prod.map F G) (fun z => U z.1 + W z.2) (v+w) (a+b) := by
  obtain ⟨p,c,hp,hp₀,hp₁,hp₂,hp₃⟩ := h.law
  obtain ⟨q,d,hq,hq₀,hq₁,hq₂,hq₃⟩ := g.law
  have hf : MeasurePreserving F μ (μ.map F) := ⟨h.meas,rfl⟩
  have hg : MeasurePreserving G ν (ν.map G) := ⟨g.meas,rfl⟩
  refine ⟨(hf.prod hg).measurable,h.moments.prod g.moments,fun z => p z.1 * q z.2,c+d,
    (hp.comp measurable_fst).mul (hq.comp measurable_snd),fun z => mul_nonneg (hp₀ _) (hq₀ _),
    ?_,?_,?_⟩
  · have iff₁ (x : X × Y) : 0 < p x.1 * q x.2 ↔ 0 < p x.1 ∧ 0 < q x.2 :=
      ⟨fun hx => ⟨pos_of_mul_pos_left hx (hq₀ _),pos_of_mul_pos_right hx (hp₀ _)⟩,
        fun hx => mul_pos hx.1 hx.2⟩
    have hc : Convex ℝ {x : X × Y | 0 < p x.1 * q x.2} := by
      intro x hx y hy i j hi hj hij
      exact (iff₁ _).mpr ⟨hp₁.1 ((iff₁ _).mp hx).1 ((iff₁ _).mp hy).1 hi hj hij,
        hq₁.1 ((iff₁ _).mp hx).2 ((iff₁ _).mp hy).2 hi hj hij⟩
    refine ⟨hc,?_⟩
    intro x hx y hy i j hi hj hij
    have hz := (iff₁ _).mp (hc hx hy hi hj hij)
    obtain ⟨hx₁,hx₂⟩ := (iff₁ _).mp hx
    obtain ⟨hy₁,hy₂⟩ := (iff₁ _).mp hy
    dsimp only
    rw [Real.log_mul hx₁.ne' hx₂.ne',Real.log_mul hy₁.ne' hy₂.ne',
      Real.log_mul hz.1.ne' hz.2.ne',smul_add,smul_add,add_add_add_comm]
    exact add_le_add (hp₁.2 hx₁ hy₁ hi hj hij) (hq₁.2 hx₂ hy₂ hi hj hij)
  · rw [(hf.prod hg).map_eq,hp₂,hq₂,prod_withDensity hp.ennreal_ofReal hq.ennreal_ofReal]
    simp_rw [ENNReal.ofReal_mul (hp₀ _)]
    rfl
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp₃,
      Measure.quasiMeasurePreserving_snd.ae hq₃] with z hz hw
    change 0 < p (F z.1) * q (G z.2) ∧ -Real.log (p (F z.1) * q (G z.2)) = _
    refine ⟨mul_pos hz.1 hw.1,?_⟩
    rw [Real.log_mul hz.1.ne' hw.1.ne',neg_add,hz.2,hw.2]
    ring

end Planar.QP
