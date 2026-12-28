import KMRay

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

abbrev Face := Bool × Fin 3

def outer (i : Face) (z : E) : ℝ :=
  if i.1 then ![z 0,z 1-b*z 0,z 2-a*z 0-k*z 1] i.2 else -z i.2

def base (i : Face) : ℝ := if i.1 then 1 else 0

def rate (i : Face) (η : ℝ) (z : E) :=
  (if i.1 then ![2-η,1-η,speed+2-η] i.2 else 0)-outer i z

theorem outer_lin (i : Face) (z q : E) (γ r : ℝ) :
    outer i (γ • z + r • q) = γ*outer i z+r*outer i q := by
  rcases i with ⟨b,j⟩
  cases b <;> fin_cases j <;> simp [outer] <;> ring

def model (γ η : ℝ) (t : ℝ) : Set E :=
  {x | 0 ≤ t-γ*η ∧ x ∈ slice γ (t-γ*η)}

theorem model_iff (γ η : ℝ) (z q : E) (r t : ℝ) :
    γ • z + (r*t) • q ∈ model γ η t ↔
      0 ≤ t-γ*η ∧ ∀ i, r*t*outer i q ≤ t*base i+γ*rate i η z := by
  have he : ∀ i, r*t*outer i q ≤ t*base i+γ*rate i η z ↔
      outer i (γ • z+(r*t) • q) ≤ t*base i +
        γ*(if i.1 then ![2-η,1-η,speed+2-η] i.2 else 0) := by
    intro i
    rw [outer_lin,rate]
    constructor <;> intro h <;> linarith only [h]
  simp_rw [he]
  generalize γ • z + (r*t) • q = w
  simp only [model,slice,cut,mem_setOf_eq,mem_Icc,Face,Prod.forall,Bool.forall_bool,
    Fin.forall_fin_succ]
  have aux (x y z : ℝ) : ![x,y,z] 2 = z := rfl
  norm_num [base,outer,aux]
  intro _
  change ((0 ≤ w 0 ∧ _) ∧ (0 ≤ w 1 ∧ _) ∧ 0 ≤ w 2 ∧ _) ↔
    (0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2) ∧ _ ∧ _ ∧ (w 2 ≤ t+γ*(speed+2-η)+k*w 1+a*w 0)
  constructor <;> intro h
  all_goals repeat' apply And.intro
  all_goals linarith

def radial (i : Face) (r : ℝ) := if i.1 then 1 else r

structure Strip (i : Face) (p : ℝ → E) (L ρ : ℝ) : Prop where
  pos : 0 < ρ
  small : ρ ≤ 1
  side : ρ ≤ L
  graph : ∀ h ∈ Icc (-L) L, outer i (p h) = base i-h
  margin : ∀ h ∈ Icc (-L) L, ∀ j, j ≠ i → outer j (p h) ≤ base j-ρ
  continuous : Continuous p

structure Bounded (B η : ℝ) (z : E) : Prop where
  param : |η| ≤ B
  rates : ∀ j, |rate j η z| ≤ B

theorem base_nonneg (i : Face) : 0 ≤ base i := by unfold base; split <;> norm_num
theorem radial_bounds (i : Face) (hr : r ∈ Ioc (0:ℝ) 1) :
    r ≤ radial i r ∧ radial i r ≤ 1 := by
  unfold radial; split <;> simp [hr.2]

theorem radial_base (i : Face) (r : ℝ) :
    radial i r * base i = base i := by
  unfold radial base
  split <;> simp
end Planar.JW.Patch
