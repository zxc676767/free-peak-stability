import QPMarginal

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


variable {F' : Vec n → Vec n} {U' p : Vec n → ℝ}

theorem Prefix.realize (h : Prefix r β n F' U' v a) :
    let P := marginal (process r β) n
    ∃ p, Density P p ∧ variance P p = v ∧ thirdMoment P p = a ∧
      stdLaw P p = (raw n).map (fun x => U' x / Real.sqrt v) := by
  let P := marginal (process r β) n
  obtain ⟨p,c,hp,hn,hs,hl,he⟩ := h.spec.law
  have m := h.spec.moments
  have hp' : Measurable (info p) := hp.log.neg
  have hc : Measurable (centered P p) := hp'.sub measurable_const
  obtain ⟨hi,hmean⟩ := transport (U':=fun x => U' x + c) hp' h.mp
    (m.one.add (integrable_const _)) (he.mono fun _ hx => hx.2)
  have hm : entropy P p = c := by
    rw [entropy,hmean,integral_add m.one (integrable_const _),m.mean]
    simp
  have ha : ∀ᵐ x ∂raw n, centered P p (F' x) = U' x := by
    filter_upwards [he] with x hx
    rw [centered,info,hx.2,hm,add_sub_cancel_right]
  obtain ⟨h₂,eq₂⟩ := transport (hc.pow_const 2) h.mp m.two (ha.mono fun _ hx => congrArg (· ^ 2) hx)
  obtain ⟨h₃,eq₃⟩ := transport (hc.pow_const 3) h.mp m.three (ha.mono fun _ hx => congrArg (· ^ 3) hx)
  have hvar : variance P p = v := eq₂.trans m.variance
  have hp₀ : ∀ᵐ x ∂P, 0 < p x := by
    have h' : ∀ᵐ x ∂(raw n).map F', 0 < p x :=
      (ae_map_iff h.spec.meas.aemeasurable (hp measurableSet_Ioi)).mpr (he.mono fun _ hx => hx.1)
    rw [h.mp.map_eq] at h'
    exact h'
  have hd : Density P p := ⟨hp,hn,hs,h.mp.map_eq.symm.trans hl,hp₀,hi,h₂,h₃⟩
  refine ⟨p,hd,hvar,eq₃.trans m.third,?_⟩
  change P.map (std P p) = _
  calc
    _ = ((raw n).map F').map (std P p) := congrArg (Measure.map _) h.mp.map_eq.symm
    _ = _ := by
      rw [Measure.map_map hd.std_meas h.spec.meas]
      exact Measure.map_congr (ha.mono fun x hx => by simp [std,hx,hvar])

end Planar.QP
