import ORMatched
import ORAttain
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

open OP
variable {M d g l z' : ℝ} {F : Dir n → ℝ}

/-- Complete geometric matching for the two-body problem, conditional only
on existence of an aligned sequence carrying the prescribed trace. -/
theorem optimal {η : ℕ → ℝ} (h : Aligned X S T H δ f)
    (hd : ∀ j, 0<η j) (h₀ : Tendsto η atTop (𝓝 0)) :
    0≤relaxed X f ∧
    (∀ t∈Ioo (0:ℝ) 1, ∀ a<factor m t*relaxed X f,
      ∀ᶠ j in atTop, a<ON.excess (S j) (T j) (2*δ j) t) ∧
    ∃ A B : ℕ → Set (Space (m+2)), Near X A ∧ Near X B ∧
      (∀ j, PR.Solid (A j) ∧ PR.Solid (B j) ∧ ON.Polytope (A j) ∧ ON.Polytope (B j) ∧
        volume.real (A j)=1 ∧ volume.real (B j)=1) ∧
      ∀ t∈Ioo (0:ℝ) 1,
        Tendsto (fun j => error 2 (ON.segment (A j) (B j) t) (A j) (B j) 0 (η j) f)
          atTop (𝓝 0) ∧
        Tendsto (fun j => ON.excess (A j) (B j) (η j) t)
          atTop (𝓝 (factor m t*relaxed X f)) := by
  obtain ⟨hn,hE⟩ := attain h
  refine ⟨hn,fun _ ht _ ha => sharp h hE.1 ht ha,?_⟩
  let d := fun j => min (η j) (1/2)
  have he : ∀ᶠ j in atTop, d j=η j :=
    (h₀.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).mono fun _ hj => min_eq_left hj.le
  have hi : ∀ j, d j∈Ioo (0:ℝ) 1 := fun j =>
    ⟨lt_min (hd j) (by norm_num),(min_le_right ..).trans_lt (by norm_num)⟩
  obtain ⟨A,B,hA,hB,hp,hℓ⟩ := matched h hE hi (h₀.congr' (he.mono fun _ hj => hj.symm))
  refine ⟨A,B,hA,hB,hp,?_⟩
  intro t ht
  obtain ⟨hs,hv⟩ := hℓ t ht
  exact ⟨hs.congr' (he.mono fun j hj => congrArg
    (fun r => error 2 (ON.segment (A j) (B j) t) (A j) (B j) 0 r f) hj),
    hv.congr' (he.mono fun j hj => congrArg (fun r => ON.excess (A j) (B j) r t) hj)⟩

end Planar.OR
