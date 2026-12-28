import LLFit
import LLProjected

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LL
open Dimension ND BP Ref

variable {n : ℕ} {s u v a b t r C D ε : ℝ}
  {A B : Set (LI.E n)} {f : Space (n+1) → ℝ}

theorem quantitative (hC : 0<C) (hU : Upper n C) (hG : Gap n) (hS : Shift n) :
    LK.BMOn (n+1) (LK.InChart Homothetic) (2*coeff n C) :=
  (overlap hC hU hG hS).transfer (coeff_pos n C)

theorem global_dist (hs : 0<1+((n+1:ℕ):ℝ)*s) (hC : 0<C) (hU : Upper n C) (hG : Gap n) (hS : Shift n) :
    ∃ D > 0, ∀ f : Space (n+1) → ℝ, Law s f → Projected s f →
      FP.dist s f ≤ D*Real.sqrt (V.errorV s f) := by
  obtain ⟨D,hD,hd⟩ := (quantitative hC hU hG hS).global_dist (Nat.succ_pos _) hs
    (mul_pos (by norm_num) (coeff_pos _ _))
  exact ⟨D,hD,fun f hf hp => hd f hf (norm_projected hf hp)⟩

/-- Only membership of the input density in the projected class is
required. All gauges participate in the infimum. -/
def modulus (n : ℕ) (s ε : ℝ) :=
  sSup {r | ∃ f : Space (n+1) → ℝ, Law s f ∧ Projected s f ∧ V.errorV s f ≤ ε ∧ FP.dist s f=r}

theorem global_modulus (hs : 0<1+((n+1:ℕ):ℝ)*s) (hC : 0<C) (hU : Upper n C) (hG : Gap n) (hS : Shift n) :
    ∃ D > 0, ∀ ε ≥ 0, modulus n s ε ≤ D*Real.sqrt ε := by
  obtain ⟨D,hD,hd⟩ := global_dist hs hC hU hG hS
  refine ⟨D,hD,?_⟩
  intro ε _
  unfold modulus
  apply Real.sSup_le
  · rintro _ ⟨f,hf,hp,hv,rfl⟩
    exact (hd f hf hp).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) hD.le)
  exact mul_nonneg hD.le (Real.sqrt_nonneg _)

end Planar.LL
