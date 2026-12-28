import ODInside
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

variable {X Y : Set (Space 2)} {p : Dual 2} {x : Space 2} {r t : ℝ}

theorem perturb {J : Profile₂} {U : Dual 2 → ℝ}
    (he : ∀ p, supVal J.body p=supVal K.body p+t*U p)
    (hu : ∀ p∈bodyPolar K.body, |U p|≤A) :
    Perturb K J A t (fun p _ => U p) := by
  refine ⟨?_,?_,fun _ _ => hu⟩
  · intro y hy q hq
    obtain ⟨x,hx,hv,_⟩ := sup_bound (solid K) q
    exact (sup_mem (solid J) hy q).trans (by rw [he,hv];gcongr;exact hq _ hx)
  intro y hy hy'
  obtain ⟨p,hp,hpy,_⟩ := touch J.hc J.hi hy'
  have hn : p≠0 := by intro e; simp [e] at hpy
  obtain ⟨a,ha,hq,hq'⟩ := normalized K hn
  refine ⟨_,hq,?_⟩
  have hl : supVal J.body p=p y := by
    obtain ⟨x,hx,hv,_⟩ := sup_bound (solid J) p
    exact le_antisymm (by rw [hv,hpy];exact hp _ hx) (sup_mem (solid J) hy p)
  rw [← hq',← he,OC.sup_smul (solid J) p ha,hl]
  rfl

theorem realize (hy : PR.Solid Y) {U : Dual 2 → ℝ}
    (he : ∀ p, supVal Y p=supVal K.body p+t*U p)
    (ht : 0<t) (hs : t*A<1)
    (hu : ∀ p∈bodyPolar K.body, |U p|≤A) :
    ∃ J : Profile₂, J.body=Y ∧ Perturb K J A t (fun p _ => U p) := by
  have hi : 0∈interior Y := by
    apply inside hy K
    intro p hp hv
    rw [he,hv]
    linarith only [hs,mul_le_mul_of_nonneg_left (abs_le.mp (hu p hp)).1 ht.le]
  exact ⟨LD.ofBody volume hy.convex hi hy.compact,rfl,perturb (J:=LD.ofBody volume hy.convex hi hy.compact) he hu⟩

end Planar.OD
