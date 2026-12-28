import JGTVReverse

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

/-- Best relative displacement of the two secant levels. -/
def shapeDist (s u v : ℝ) (f : Space n → ℝ) := sInf (Set.range (discrepancy s u v f))

theorem shape_nonneg (s u v : ℝ) (f : Space n → ℝ) : 0 ≤ shapeDist s u v f := by
  apply le_csInf (range_nonempty _)
  rintro _ ⟨z,rfl⟩
  exact delta_nn _ _

theorem shape_le (s u v : ℝ) (f : Space n → ℝ) (z : Space n) :
    shapeDist s u v f ≤ discrepancy s u v f z := by
  refine csInf_le ?_ ⟨z,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨z,rfl⟩
  exact delta_nn _ _

/-- Two-sided equivalence for small deficits, with no quantitative
Brunn--Minkowski hypothesis. Neither infimum needs to be attained. -/
theorem equivalence (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : JS.Roots n s u v) :
    ∃ C > 0, ∃ ε > 0, ∀ f : Space n → ℝ, Law s f → V.errorV s f ∈ Ioo 0 ε →
      FP.dist s f ≤ C*(V.errorV s f + shapeDist s u v f) ∧
      shapeDist s u v f ≤ C*(V.errorV s f + FP.dist s f) := by
  obtain ⟨A,hA,ha⟩ := near_upper hn hs h
  obtain ⟨B,hB,hb⟩ := near_reverse hn hs h
  refine ⟨max A B,hA.trans_le (le_max_left _ _),JS.near_iff.mp ?_⟩
  filter_upwards [ha,hb,JS.near_data n s] with f h₁ h₂ hf
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left A B)
      (add_nonneg hf.2.le (shape_nonneg s u v f)))
    rw [← div_le_iff₀' hA,← sub_le_iff_le_add']
    apply le_csInf (range_nonempty _)
    rintro _ ⟨z,rfl⟩
    rw [sub_le_iff_le_add',div_le_iff₀' hA]
    exact h₁ z
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right A B)
    (add_nonneg hf.2.le (FP.bounds hf.1 hn hs).1))
  rw [← div_le_iff₀' hB,← sub_le_iff_le_add']
  apply FP.lower hf.1 hn hs
  intro g hg hm
  obtain ⟨z,hz⟩ := h₂ g hg hm
  rw [sub_le_iff_le_add',div_le_iff₀' hB]
  exact (shape_le s u v f z).trans hz

end Planar.JGTV
