import BEPTransfer
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEP
open Dimension NP NJ OP OQ BEO
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}
variable {ε : ℕ → ℝ}

/-- Uniform over every translated family of test bodies with a shared
diameter bound, even if the test body is chosen after the base polytope. -/
theorem uniform [Nontrivial (Space n)] (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hk : PR.Solid K) (hi : 0∈interior K)
    (h : BDN.Coupled K p S ε) (R : ℝ) {e : ℝ} (he : 0<e) :
    ∀ᶠ j in atTop, ∀ Y : Set (Space n), PR.Solid Y → Metric.diam Y ≤ R →
      |difference s c (S j) p (ε j) Y| < e := by
  by_cases hb : ∃ B : Set (Space n), PR.Solid B ∧ Metric.diam B ≤ R
  · obtain ⟨B,hB,hR⟩ := hb
    let Q := fun j Y => |difference s c (S j) p (ε j) Y| < e
    have hh (j) : ∃ A : Set (Space n), PR.Solid A ∧ Metric.diam A ≤ R ∧
        (Q j A → ∀ Y : Set (Space n), PR.Solid Y → Metric.diam Y ≤ R → Q j Y) := by
      by_cases hg : ∀ Y : Set (Space n), PR.Solid Y → Metric.diam Y ≤ R → Q j Y
      · exact ⟨B,hB,hR,fun _ => hg⟩
      push_neg at hg
      obtain ⟨Y,hy,hr,hn'⟩ := hg
      exact ⟨Y,hy,hr,fun h' => False.elim (hn' h')⟩
    choose Y hy hr hq using hh
    have ht := (diameter hn hs hc hk hi h hy hr).abs
    rw [abs_zero] at ht
    exact (ht.eventually_lt_const he).mono fun j hj => hq j hj
  exact Eventually.of_forall fun _ B hB hR => False.elim (hb ⟨B,hB,hR⟩)

theorem transfer_eventually [Nontrivial (Space n)] (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hk : PR.Solid K) (hi : 0∈interior K)
    (h : BDN.Coupled K p S ε) (hy : ∀ᶠ j in atTop, PR.Solid (Y j) ∧ Metric.diam (Y j)≤R) :
    Tendsto (fun j => difference s c (S j) p (ε j) (Y j)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  filter_upwards [hy,uniform hn hs hc hk hi h R he] with j hj hu
  rw [Real.dist_eq,sub_zero]
  exact hu _ hj.1 hj.2

end Planar.BEP
