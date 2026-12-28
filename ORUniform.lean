import ORPoly
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON
variable {k : ℕ} {ξ : Space (m+2)}

/-- Extremal value of the moving-base relaxation. -/
def Exact (X : Set (Space (m+2))) (ξ : Space (m+2)) (k : ℕ)
    (f : Dir (m+2) → ℝ) (E : ℝ) :=
  Moving X ξ k f E ∧ ∀ b>E, ¬Moving X ξ k f b

theorem uniform_interior {P : ℕ → ℝ → Prop}
    (h : ∀ τ : ℕ → ℝ, (∀ j, τ j∈Ioo (0:ℝ) 1) → ∀ᶠ j in atTop, P j (τ j)) :
    ∀ᶠ j in atTop, ∀ t∈Ioo (0:ℝ) 1, P j t := by
  have pick (j) : ∃ t∈Ioo (0:ℝ) 1, P j t → ∀ s∈Ioo (0:ℝ) 1, P j s := by
    by_cases he : ∀ s∈Ioo (0:ℝ) 1, P j s
    · exact ⟨1/2,by constructor <;> norm_num,fun _ => he⟩
    push_neg at he
    obtain ⟨s,hs,he⟩ := he
    exact ⟨s,hs,fun h => (he h).elim⟩
  choose τ hτ hP using pick
  exact (h τ hτ).mono (fun j hj => hP j hj)

theorem uniform_energy (hy : PR.Solid Y)
    (hs : ∀ j, PR.Solid (S j)) (ht : ∀ j, PR.Solid (T j))
    (hS : Near Y S) (hT : Near Y T)
    (hz : PR.Solid Z) (hw : PR.Solid W)
    (hd : ∀ j, 0<δ j) (hdiff : ∀ j, Diff (S j) (T j) Z W (δ j))
    (hh : |Q Y Z W-E|<ε) (hξ : ξ∈interior Y)
    (hf : Good k f) (hl : error k Y Z W ξ 1 f<ε) :
    ∀ᶠ j in atTop, ∀ t∈Ioo (0:ℝ) 1,
      ξ∈interior (ON.segment (S j) (T j) t) ∧
      error k (ON.segment (S j) (T j) t) (S j) (T j) ξ (δ j) f<ε ∧
      |energy (S j) (T j) (δ j) t-E|<ε := by
  refine uniform_interior fun τ hτ => ?_
  have hi := fun j => Ioo_subset_Icc_self (hτ j)
  have hL := hS.interval hT hy hs ht hi
  have h₁ := fun j => stable (hs j) (ht j) (hi j)
  have hv := continuous_Q hy hz hw h₁ (fun _ => hz) (fun _ => hw) hL
    (constant_near _) (constant_near _)
  have hu := loss_limit hy hz hw h₁ (fun _ => hz) (fun _ => hw) hL
    (constant_near _) (constant_near _) hξ hf 1
  filter_upwards [centers hy hξ h₁ hL,hu.eventually_lt_const hl,
    (hv.sub_const E).abs.eventually_lt_const hh] with j hj hj' hj''
  rw [convert_error (hdiff j) (hd j),←identify (hs j) (ht j) hz hw (hdiff j) (hd j) (hτ j)]
  exact ⟨hj,hj',hj''⟩

end Planar.OR
