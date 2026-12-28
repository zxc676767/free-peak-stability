import QPSeries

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


def limitProb (r : ℕ) (β : ℝ) :=
  asProb (QE.limitLaw (u r β) (QB.v r β)) inferInstance

def indices (r j : ℕ) := B r (j+1)

theorem indices_strict (hr : 0 < r) : StrictMono (indices r) :=
  fun _ _ h => B_strict hr (Nat.succ_lt_succ h)

variable {p : Family}

theorem subsequence (h : Rate r β) (g : Series (process r β) p) :
    Tendsto (g.normalized ∘ indices r) atTop (𝓝 (limitProb r β)) :=
  weak h (fun j => g.law_prob (indices r j)) (fun j =>
    (endpoint h j (g.density _)).2.2)

theorem fails (h : Rate r β) (g : Series (process r β) p) :
    ¬Tendsto g.normalized atTop (𝓝 (asProb QE.normal QE.normal_prob)) := by
  intro ht
  have he := tendsto_nhds_unique (subsequence h g)
    (ht.comp (indices_strict h.r_pos).tendsto_atTop)
  have hn := QE.limit_nongaussian (u r β) h.v_pos 0 1
  simp only [one_mul,zero_add] at hn
  have hh : QE.limitLaw (u r β) (QB.v r β) = QE.normal :=
    congrArg (fun P : ProbabilityMeasure ℝ => (P : Measure ℝ)) he
  exact hn (by rw [hh];exact Measure.map_id.symm)

end Planar.QP
