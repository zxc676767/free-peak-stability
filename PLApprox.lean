import PKMoments
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PL
open PK JD Dimension NP NJ LD LY JS LU JGTV ND Ref LK LP NA OD PI
variable {K : Profile₂} {s u v r l y : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x ξ : Space 2} {b V : Dual 2 → Space 2 → ℝ}
  {hk : PR.Solid X} {hz : z∈interior X}
variable {l₀ : JD.Test Z} {B L : ℝ → ℝ} {a c : ℝ}
variable {A C : Set (Dual 2)} {p : Dual 2}

theorem approximation (μ : Measure (Dual 2)) [IsFiniteMeasure μ] (ha : MeasurableSet A)
    (hc : IsClosed C) (hd : Disjoint C A) :
    ∃ f : ℕ → C(Dual 2,ℝ), (∀ j p, f j p ∈ Icc (0:ℝ) 1) ∧ (∀ j, EqOn (f j) 0 C) ∧
      ∀ᵐ p ∂μ, ∀ᶠ j in atTop, f j p = A.indicator (fun _ => (1:ℝ)) p := by
  obtain ⟨ε,hε,he⟩ := ENNReal.exists_pos_sum_of_countable (one_ne_zero : (1:ℝ≥0∞)≠0) ℕ
  choose S hs hs' hu using fun j =>
    ha.exists_isClosed_diff_lt (measure_ne_top μ A) (ENNReal.coe_pos.mpr (hε j)).ne'
  choose D ht ht' hv using fun j =>
    ha.compl.exists_isClosed_diff_lt (measure_ne_top μ Aᶜ) (ENNReal.coe_pos.mpr (hε j)).ne'
  have hdis (j : ℕ) : Disjoint (C ∪ D j) (S j) :=
    disjoint_union_left.mpr ⟨hd.mono_right (hs j),disjoint_compl_left.mono (ht j) (hs j)⟩
  choose f hf hf' hb using fun j =>
    exists_continuous_zero_one_of_isClosed (hc.union (ht' j)) (hs' j) (hdis j)
  refine ⟨f,hb,fun j p hp => hf j (Or.inl hp),?_⟩
  have he' := he.trans_le (le_top : (1:ℝ≥0∞)≤⊤)
  have h₁ := ae_eventually_not_mem (μ:=μ) (s:=fun j => A \ S j)
    (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => (hu j).le) he').ne
  have h₂ := ae_eventually_not_mem (μ:=μ) (s:=fun j => Aᶜ \ D j)
    (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => (hv j).le) he').ne
  filter_upwards [h₁,h₂] with p hp hq
  filter_upwards [hp,hq] with j h₃ h₄
  by_cases ha' : p∈A
  · rw [indicator_of_mem ha']
    exact hf' j (by_contra fun hn => h₃ ⟨ha',hn⟩)
  simp only [indicator,ha',if_false]
  exact hf j (Or.inr (by_contra fun hn => h₄ ⟨ha',hn⟩))
end Planar.PL
