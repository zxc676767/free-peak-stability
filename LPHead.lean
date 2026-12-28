import LPBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

def roof (A : Set E) (Y : E →ₗ[ℝ] ℝ) (p : ℝ) :=
  sSup ((fun w => Y w - p*w.1) '' A)

def right (A : Set E) := sSup (Prod.fst '' A)
def left (A : Set E) := sInf (Prod.fst '' A)

theorem roof_eq (h : Exposed A Y X) (p : ℝ) :
    roof A Y p = Y (X p) - p*(X p).1 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨X p,(h p).1,rfl⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact (h p).2 w hw

theorem roof_ge (h : Exposed A Y X) (p q : ℝ) :
    roof A Y p + (p-q)*(X p).1 ≤ roof A Y q := by
  rw [roof_eq h p,roof_eq h q]
  linarith only [(h q).2 _ (h p).1]

theorem roof_diff (h : Exposed A Y X) {M : ℝ} (hm : ∀ x∈A, |x.1| ≤ M) (p q : ℝ) :
    |roof A Y p - roof A Y q| ≤ M*|p-q| := by
  have aux (a b v : ℝ) (hv : |v| ≤ M) : (a-b)*v ≤ M*|a-b| := by
    rw [mul_comm M]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have h₁ := aux q p _ (hm _ (h p).1)
  rw [abs_sub_comm q p] at h₁
  have h₂ := aux p q _ (hm _ (h q).1)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,roof_ge h p q,roof_ge h q p]

theorem range_eq (P : KL.Face A Y) : left A=P.l ∧ right A=P.r := by
  unfold left right
  rw [← P.range_eq,csInf_Icc P.lr,csSup_Icc P.lr]
  exact ⟨rfl,rfl⟩

theorem x_bound (P : KL.Face A Y) (h : Exposed A Y X) (p : ℝ) :
    (X p).1 ∈ Icc (left A) (right A) := by
  rw [(range_eq P).1,(range_eq P).2]
  exact P.support _ (h p).1

end Planar.LP
