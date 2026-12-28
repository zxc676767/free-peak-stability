import QPCumulant
import QISurjection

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


theorem Series.linear_ac {P : Measure SeqR} {p : Family} (g : Series P p)
    (m : ℕ) (A : SeqR →L[ℝ] Vec m) (hA : Function.Surjective A) : P.map A ≪ volume :=
  surjections (fun n _ => (g.density n).ac) m A hA

/-- A single process, all prefix lengths and the non-Gaussian subsequence.
The convergence statements use the weak topology on probability measures. -/
theorem counterexample (hβ : β ∈ Ioo (0:ℝ) 1) :
    ∃ (P : Measure SeqR) (p : Family) (g : Series P p) (C : ℝ) (d : ℕ → ℕ)
      (Q : ProbabilityMeasure ℝ) (z : ℝ),
      PL.LC P ∧
      (∀ m : ℕ, ∀ ι : Fin m ↪ ℕ, P.map (fun x i => x (ι i)) ≪ volume) ∧
      (∀ m : ℕ, ∀ A : SeqR →L[ℝ] Vec m, Function.Surjective A → P.map A ≪ volume) ∧
      0 < C ∧ (∀ n : ℕ, 0 < n → |varN P p n - β*n| ≤ C * Real.sqrt n) ∧
      Tendsto (fun n => varN P p n / n) atTop (𝓝 β) ∧
      StrictMono d ∧ (∀ j, 0 < d j ∧ varN P p (d j) = β*d j) ∧
      Tendsto (g.normalized ∘ d) atTop (𝓝 Q) ∧
      (∀ m s : ℝ, (Q : Measure ℝ) ≠ QE.normal.map (fun x => m+s*x)) ∧
      ¬Tendsto g.normalized atTop (𝓝 (asProb QE.normal QE.normal_prob)) ∧
      (∃ t δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, QC.Phi t + δ < (laws P p (d j)).real (Iic t)) ∧
      z < 0 ∧ Moments (Q : Measure ℝ) (fun x => x) 1 z ∧
      Tendsto (fun j => ∫ x, x^3 ∂laws P p (d j)) atTop (𝓝 z) ∧
      ¬Tendsto (fun n => thirdN P p n / (Real.sqrt n)^3) atTop (𝓝 0) := by
  obtain ⟨r,h⟩ := exists_rate hβ.1 hβ.2
  obtain ⟨p,g,hv⟩ := series h
  have hm := QE.limit_moments (u r β) (QB.v r β)
  rw [limit_variance h] at hm
  have hp := h.v_pos
  refine ⟨process r β,p,g,5+r,indices r,limitProb r β,-(QB.v r β)^3/135,
    g.lc,g.projections,g.linear_ac,by positivity,hv,ratio hv,indices_strict h.r_pos,
    fun j => ⟨h.B_pos j,(endpoint h j (g.density _)).1⟩,subsequence h g,
    QE.limit_nongaussian _ hp,fails h g,?_,div_neg_of_neg_of_pos
      (neg_neg_of_pos (pow_pos hp 3)) (by norm_num),hm,third_convergence h g,third_not_small h g⟩
  exact persistent_gap h (W:=laws (process r β) p ∘ indices r)
    (fun j => (endpoint h j (g.density _)).2.2)

end Planar.QP
