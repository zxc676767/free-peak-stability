import QPAll
import QPVersion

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


def EndLaw (r : ℕ) (β : ℝ) (j : ℕ) (Q : Measure ℝ) : Prop :=
  ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ Integrable (fun x => x^2) P ∧
    (∫ x, x^2 ∂P) = β * B r j ∧ Q = (QE.law P (e r β j)).map (QE.obs (c r β j) (L r β j))

theorem bridge (h : Rate r β) (j : ℕ) :
    let n := B r (j+1)
    let M := marginal (process r β) n
    ∃ p, Density M p ∧ variance M p = β*n ∧ thirdMoment M p = thirdSum r β (j+1) ∧
      EndLaw r β j (stdLaw M p) := by
  obtain ⟨F,U,g⟩ := completed h j
  obtain ⟨H,hH,hg⟩ := end_segment h j
  have d := g.append h.r_pos _ le_rfl hg
  have eq : β * (B r j : ℝ) + (V (c r β j) + e r β j) =
      β * ((B r j + r * N j : ℕ) : ℝ) := by
    rw [c,e,h.exact_end (N_ge j)]
    push_cast
    ring
  rw [eq,show thirdSum r β j + (QL.third (c r β j)+2*e r β j) = thirdSum r β (j+1)
    by simp [thirdSum,Finset.sum_range_succ]] at d
  obtain ⟨p,hp,hv,ha,he⟩ := d.realize
  dsimp only
  rw [B_succ]
  have m := g.spec.moments
  let P := (raw (B r j)).map U
  have hu : MeasurePreserving U (raw (B r j)) P := ⟨m.meas,rfl⟩
  have hi : Integrable (fun x => x^2) P := (hu.integrable_comp
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^2) P)).mp m.two
  have h₂ : (∫ x, x^2 ∂P) = β * B r j := by
    rw [← hu.map_eq,integral_map m.meas.aemeasurable (by fun_prop)]
    exact m.variance
  refine ⟨p,hp,hv,ha,P,isProbabilityMeasure_map m.meas.aemeasurable,hi,h₂,?_⟩
  have ht := (hu.prod hH).comp (chart_cut _ _).source
  rw [he,QE.law,← ht.map_eq,Measure.map_map (QE.obs_cont _ _).measurable ht.measurable]
  unfold L
  rw [B_succ]
  rfl

theorem endpoint (h : Rate r β) (j : ℕ) {p : Vec (B r (j+1)) → ℝ}
    (hp : Density (marginal (process r β) (B r (j+1))) p) :
    let M := marginal (process r β) (B r (j+1))
    variance M p = β * B r (j+1) ∧ thirdMoment M p = thirdSum r β (j+1) ∧
      EndLaw r β j (stdLaw M p) := by
  obtain ⟨q,hq,hv,ha,hl⟩ := bridge h j
  obtain ⟨h₁,h₂,h₃⟩ := hp.same hq
  exact ⟨h₁.trans hv,h₂.trans ha,h₃.symm ▸ hl⟩

end Planar.QP
