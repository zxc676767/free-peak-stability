import QPLimit
import QIProject
import PLCompactLaw
import PLRegular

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


abbrev Family := ∀ n : ℕ, Vec n → ℝ
abbrev varN (P : Measure SeqR) (p : Family) (n : ℕ) := variance (marginal P n) (p n)
abbrev thirdN (P : Measure SeqR) (p : Family) (n : ℕ) := thirdMoment (marginal P n) (p n)
abbrev laws (P : Measure SeqR) (p : Family) (n : ℕ) := stdLaw (marginal P n) (p n)

structure Series (P : Measure SeqR) (p : Family) : Prop where
  prob : IsProbabilityMeasure P
  density : ∀ n, Density (marginal P n) (p n)
  positive : ∀ n, 0 < n → 0 < varN P p n

variable {P : Measure SeqR} {p : Family}

theorem Series.projections (g : Series P p) (m : ℕ) (ι : Fin m ↪ ℕ) :
    P.map (fun x i => x (ι i)) ≪ volume :=
  QP.projections (fun n _ => (g.density n).ac) m ι

theorem Series.lc (g : Series P p) : PL.LC P := by
  letI := g.prob
  exact PL.infinite fun n _ => PL.finite_lc (g.density n)

theorem Series.law_prob (g : Series P p) (n : ℕ) : IsProbabilityMeasure (laws P p n) := by
  letI := g.prob
  letI : IsProbabilityMeasure (marginal P n) := isProbabilityMeasure_map (pre_meas n).aemeasurable
  exact (g.density n).prob

def Series.normalized (g : Series P p) (n : ℕ) := asProb (laws P p n) (g.law_prob n)

theorem series (h : Rate r β) :
    ∃ p, Series (process r β) p ∧
      ∀ n : ℕ, 0 < n → |varN (process r β) p n - β*n| ≤ (5+r)*Real.sqrt n := by
  have hex (n : ℕ) :
      ∃ p, Density (marginal (process r β) n) p ∧ (0 < n →
        0 < variance (marginal (process r β) n) p ∧
        |variance (marginal (process r β) n) p - β*n| ≤ (5+r)*Real.sqrt n) := by
    by_cases hn : 0 < n
    · obtain ⟨p,hp,hv,he⟩ := all_lengths h n hn
      exact ⟨p,hp,fun _ => ⟨hv,he⟩⟩
    · obtain ⟨q,hq,_⟩ := (start r β).realize
      have hn' : n = B r 0 := by rw [B_zero];omega
      subst n
      exact ⟨q,hq,fun h => (hn h).elim⟩
  choose p hp hq using hex
  exact ⟨p,⟨inferInstance,hp,fun n hn => (hq n hn).1⟩,fun n hn => (hq n hn).2⟩

end Planar.QP
