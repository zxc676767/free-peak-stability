import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Tactic.Linarith

noncomputable section
open Set Filter Metric
open scoped Topology Classical
namespace Planar.BCM
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A S T : Set X} {I : Set ℝ} {f : ℝ → X → ℝ} {a b c B : ℝ}


def low (A : Set X) (f : ℝ → X → ℝ) (B c : ℝ) := {x ∈ A | f c x ≤ B}

def hit (A : Set X) (f : ℝ → X → ℝ) (B a b : ℝ) (T : Set X) :=
  {c ∈ Icc a b | (T ∩ low A f B c).Nonempty}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem interval_cover
    (hq : ∀ x∈A, Convex ℝ {c∈I | B < f c x})
    (ha : a∈I) (hb : b∈I) (hj : c∈Icc a b) :
    low A f B c ⊆ low A f B a ∪ low A f B b := by
  intro x hx
  by_cases h₁ : f a x ≤ B
  · exact Or.inl ⟨hx.1,h₁⟩
  by_cases h₂ : f b x ≤ B
  · exact Or.inr ⟨hx.1,h₂⟩
  have hh := (hq x hx.1).ordConnected.out ⟨ha,lt_of_not_ge h₁⟩ ⟨hb,lt_of_not_ge h₂⟩ hj
  exact False.elim (not_lt_of_ge hx.2 hh.2)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem bracket (hv : Convex ℝ I) (hc : ∀ x∈A, ContinuousOn (fun d => f d x) I)
    (ha : a∈I) (hb : b∈I) (hj : c∈Icc a b) {x : X} (hx : x∈A) (hy : B<f c x) :
    ∃ u∈I, ∃ v∈I, B<f u x ∧ B<f v x ∧
      ∃ δ>0, ball c δ ∩ Icc a b ⊆ Icc u v := by
  have hi := hv.ordConnected.out ha hb
  have hn : {d | B<f d x}∈𝓝[I] c := (hc x hx c (hi hj)) (lt_mem_nhds hy)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp hn
  let u := max a (c-δ/2)
  let v := min b (c+δ/2)
  have hu : u ≤ c := max_le hj.1 (sub_le_self _ (by positivity))
  have hw : c ≤ v := le_min hj.2 (le_add_of_nonneg_right (by positivity))
  have h₁ : u∈I := hi ⟨le_max_left _ _,hu.trans hj.2⟩
  have h₂ : v∈I := hi ⟨hj.1.trans hw,min_le_left _ _⟩
  refine ⟨u,h₁,v,h₂,hd ⟨?_,h₁⟩,hd ⟨?_,h₂⟩,δ/2,half_pos hδ,?_⟩
  · rw [Real.ball_eq_Ioo]
    exact ⟨lt_of_lt_of_le (by linarith only [hδ]) (le_max_right a (c-δ/2)),
      hu.trans_lt (lt_add_of_pos_right _ hδ)⟩
  · rw [Real.ball_eq_Ioo]
    exact ⟨(sub_lt_self _ hδ).trans_le hw,
      lt_of_le_of_lt (min_le_right b (c+δ/2)) (by linarith only [hδ])⟩
  rintro d ⟨h₃,h₄⟩
  rw [Real.ball_eq_Ioo] at h₃
  exact ⟨max_le h₄.1 h₃.1.le,le_min h₄.2 h₃.2.le⟩

end Planar.BCM