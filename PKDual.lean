import PKFamily
import PKTensor
import PIResult
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PK
open JD Dimension NP NJ LD LY JS LU JGTV ND Ref LK LP NA OD PI
variable {K : Profile₂} {s u v r l y : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x ξ : Space 2} {b V : Dual 2 → Space 2 → ℝ}
  {hk : PR.Solid X} {hz : z∈interior X}

def Polar (s : ℝ) (K : Profile₂) (x : Space 2) (l₀ : JD.Test Z) :=
  ∀ b r, Admissible s K x b r → ∀ ξ, pair (PI.μ s) l₀ (fit s K x b r ξ) ≤ 0

theorem weak {l₀ : JD.Test Z} (hs : 0<1+((2:ℕ):ℝ)*s) (hu : Continuous U)
    (hp : Polar s K x l₀) (ha : Admissible s K x b r) (ξ : Space 2) :
    (1+2*s)/4*pair (PI.μ s) l₀ (signal s u v K U) ≤ PI.score s u v K U x b r ξ := by
  have hs' : 0<1+2*s := by push_cast at hs; exact hs
  have hi := signal_int hs K hu u v
  have hj := ha.fit_int hs ξ
  unfold PI.score
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply le_trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right (hp _ _ ha ξ)))
  rw [pair,pair,←integral_sub (test_int l₀ hi) (test_int l₀ hj)]
  refine integral_mono ((test_int l₀ hi).sub (test_int l₀ hj)) (hi.sub hj).abs ?_
  intro t
  simp only [Pi.sub_apply,←mul_sub]
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) (l₀.bd t))

theorem duality (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X)
    (x : Space 2) :
    ∃ l₀ : JD.Test Z, Polar s (prof hk hz) x l₀ ∧
      sInf (PE.scores hk hz s u v U x)=
        (1+2*s)/4*pair (PI.μ s) l₀ (signal s u v (prof hk hz) U) := by
  letI := PI.finite hs
  have hs' : 0<1+2*s := by push_cast at hs;exact hs
  have hc : 0<(1+2*s)/4 := by positivity
  have hu := hl.2.2.2.2.2.2.2.2.1
  rw [PI.scores_eq hs h hl]
  let D := {a | ∃ b r ξ, Admissible s (prof hk hz) x b r ∧
    a=PI.score s u v (prof hk hz) U x b r ξ}
  have hn : D.Nonempty := ⟨_,_,_,0,zero _ _ _,rfl⟩
  have hb : BddBelow D := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,_,rfl⟩
    exact mul_nonneg hc.le (integral_nonneg fun _ => abs_nonneg _)
  obtain ⟨l₀,hq,hp⟩ := (cone hs (prof hk hz) x).separate (signal_int hs _ hu u v)
    (d:=sInf D/((1+2*s)/4)) (by
      rintro _ ⟨b,r,ξ,ha,rfl⟩
      rw [div_le_iff₀ hc,mul_comm]
      exact csInf_le hb ⟨b,r,ξ,ha,rfl⟩)
  have hpol : Polar s (prof hk hz) x l₀ := fun b r ha ξ => hp _ ⟨b,r,ξ,ha,rfl⟩
  refine ⟨l₀,hpol,le_antisymm ?_ (le_csInf hn ?_)⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hc).mp hq
  rintro _ ⟨_,_,ξ,ha,rfl⟩
  exact weak hs hu hpol ha ξ
end Planar.PK
