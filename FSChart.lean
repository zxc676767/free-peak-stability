import FSFit
import FSUniform

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s m x y ε b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l v : ℝ}

variable {δ η r : ℝ} {f g : Space 1 → ℝ}
open V.Free

def energy (s l : ℝ) := Real.exp (-((1+s)*l))*l^2
def away (s δ l : ℝ) := if δ ≤ l then energy s l else 0
def tailE (s δ : ℝ) (A : ℝ → ℝ) := ∫ u in I, away s δ (A u)

theorem tail_nn (s δ : ℝ) (A : ℝ → ℝ) : 0 ≤ tailE s δ A := by
  apply integral_nonneg
  intro u
  simp only [away,energy]
  split <;> positivity

theorem Mix.tail_int (h : Mix s R α β A) (hs : 0 < 1+s) (δ : ℝ) :
    IntegrableOn (fun u => away s δ (A u)) I := by
  have he : (fun u => away s δ (A u)) = {u | δ ≤ A u}.indicator (fun u => energy s (A u)) := by
    ext u
    simp only [away,Set.indicator,mem_setOf_eq]
  rw [he]
  exact (h.cost hs).1.integrable.indicator (measurableSet_le measurable_const h.meas)

theorem Mix.gap (h : Mix s R α β A) (hs : 0 < 1+s)
    (hr : ∀ l : ℝ, δ ≤ l → penalty s l ≤ (1-r)*energy s l) :
    armDiff s R (intercept s α A) (slope s β A) + r*tailE s δ A ≤ FS.cost s R := by
  apply (add_le_add_right (h.arm_le hs) _).trans
  have hi : IntegrableOn (fun u => penalty s (A u)) I := (h.prod_int hs).abs.integral_prod_left
  rw [(h.cost hs).2,tailE,← integral_const_mul,← integral_add hi ((h.tail_int hs δ).const_mul r)]
  apply integral_mono (hi.add ((h.tail_int hs δ).const_mul r)) (h.cost hs).1
  intro u
  change penalty s (A u)+r*away s δ (A u) ≤ energy s (A u)
  by_cases hu : δ ≤ A u
  · rw [away,if_pos hu]
    linarith only [hr _ hu]
  rw [away,if_neg hu,mul_zero,add_zero]
  exact penalty_le hs (h.nn _)

structure Arm (s : ℝ) where
  R : ℝ → ℝ
  α : ℝ
  β : ℝ
  A : ℝ → ℝ
  mix : Mix s R α β A

def Arm.a (U : Arm s) := intercept s U.α U.A
def Arm.u (U : Arm s) := slope s U.β U.A

structure Chart (s : ℝ) (f : Space 1 → ℝ) where
  hs : 0 < 1+s
  hf : Law s f
  L : Arm s
  J : Arm s
  total : ∀ t ∈ BP.interval s, L.R t+J.R t=BP.radius s f t
  realize : ∀ a b u v : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ u → 0 ≤ v → a+b+(u+v)/(1+s)=1 → 0<u+v →
      ∃ g : Space 1 → ℝ, Law s g ∧ BL.ProfileOf g (BP.high s ((a+b)/(u+v))) ∧ M g = M f ∧
        BL.tv f g = armDiff s L.R a u/2 + armDiff s J.R b v/2

theorem chart (hf : Law s f) (hs : 0 < 1+s) : Nonempty (Chart s f) := by
  obtain ⟨R,S,hr,ht,he,hg⟩ := FSO.arms hf hs
  obtain ⟨a,u,A,hA⟩ := mixture hr
  obtain ⟨b,v,B,hB⟩ := mixture ht
  exact ⟨hs,hf,⟨R,a,u,A,hA⟩,⟨S,b,v,B,hB⟩,he,hg⟩

namespace Chart
variable (X : Chart s f)
def q := cost s X.L.R + cost s X.J.R
def d (_X : Chart s f) := 1/(1+s)-BL.mean f
def h := X.L.a + X.J.a
def c := X.h/((1+s)*(1-X.h))
def tailCost (δ : ℝ) := tailE s δ X.L.A + tailE s δ X.J.A
def rate := X.q/2 + lost 1 s X.c
theorem tail_pos (δ : ℝ) : 0 ≤ X.tailCost δ :=
  add_nonneg (tail_nn ..) (tail_nn ..)
end Chart

end Planar.FS
