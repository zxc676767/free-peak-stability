import PIObjective
import PIMass
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PI
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {K : Profile₂} {s u v r l y : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x ξ : Space 2} {b V : Dual 2 → Space 2 → ℝ}
  {hk : PR.Solid X} {hz : z∈interior X}

theorem forward (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (ha : PE.Allowed hk hz s u v U x V)
    (r : ℝ) (ξ : Space 2) :
    let K := prof hk hz
    let b := adjust s u v K U x V (bias s K V r)
    Admissible s K x b r ∧
      PD.objective s (PE.profile hk hz s u v U x V r ξ)=score s u v K U x b r ξ := by
  intro K b
  have hb := adjust_admissible hs h hl ha r
  exact ⟨hb,l1_formula hs h hk hz hl.2.2.2.2.2.2.2.2.1 V (bias s K V r) r x ξ
    (hb.1.cont 0)⟩

theorem reverse (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (ha : Admissible s (prof hk hz) x b r)
    (ξ : Space 2) :
    let V := candidate s u v U b
    PE.Allowed hk hz s u v U x V ∧
      PD.objective s (PE.profile hk hz s u v U x V r ξ)=score s u v (prof hk hz) U x b r ξ := by
  have hv := candidate_allowed hl ha
  have he := (forward hs h hl hv r ξ).2
  rw [bias_zero hs h hl ha,adjust_candidate] at he
  exact ⟨hv,he⟩

theorem scores_eq (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X) (x : Space 2) :
    PE.scores hk hz s u v U x =
      {a | ∃ b r ξ, Admissible s (prof hk hz) x b r ∧
        a=score s u v (prof hk hz) U x b r ξ} := by
  ext a
  constructor
  · rintro ⟨V,r,ξ,ha,rfl⟩
    exact ⟨_,r,ξ,forward hs h hl ha r ξ⟩
  rintro ⟨b,r,ξ,ha,rfl⟩
  have ht := reverse hs h hl ha ξ
  exact ⟨_,r,ξ,ht.1,ht.2.symm⟩

theorem upper (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (ht : PE.Trials hk hz s u v F U x)
    (ha : Admissible s (prof hk hz) x b r) (ξ : Space 2) :
    PD.Upper s F (score s u v (prof hk hz) U x b r ξ) := by
  have hv := reverse hs h hl ha ξ
  rw [← hv.2]
  exact (ht _ hv.1 r ξ).upper

theorem infimum (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (ht : PE.Trials hk hz s u v F U x) :
    let D := {a | ∃ b r ξ, Admissible s (prof hk hz) x b r ∧
      a=score s u v (prof hk hz) U x b r ξ}
    D.Nonempty ∧ 0≤sInf D ∧ PD.Upper s F (sInf D) := by
  have he := ht.best hl
  rw [scores_eq hs h hl] at he
  exact he

end Planar.PI
