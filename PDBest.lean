import PDTrial
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PD
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {s u v y c C r : ℝ} {f g : Space 2 → ℝ} {e : planeMap}
  {F G : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}
  {P : ℕ → Space 2} {D : ℕ → Set (Space 2)} {l d : ℕ → ℝ}
  {L : ℝ → ℝ} {j : ℕ}

variable {V₁ : Dual 2 → ℝ} {x ξ : Space 2} {hk : PR.Solid X₀} {hz : z∈interior X₀}

def Allowed (hk : PR.Solid X₀) (hz : z∈interior X₀) (s u v : ℝ) (U : Dual 2 → ℝ)
    (x : Space 2) (V₁ : Dual 2 → ℝ) : Prop :=
  Continuous V₁ ∧ (∀ p, ∀ t : ℝ, 0<t → V₁ (t • p)=t*V₁ p) ∧
    (∀ p : Dual 2, p x=supVal (prof hk hz).body p → leanAt s u v 0*U p≤V₁ p)

theorem Allowed.sweep (ha : Allowed hk hz s u v U x V₁) :
    Sweep (fun _ => V₁) V₁ :=
  ⟨fun _ => ha.1,fun _ => ha.2.1,fun _ _ _ y hy => (ha.1.tendsto y).comp hy⟩

theorem basis (hl : OC.Limit s u v F m o b₀ X₀ U) (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (x : Space 2) : Allowed hk hz s u v U x (fun p => leanAt s u v 0*U p) := by
  obtain ⟨_,_,ha,hb,_,_,_,_,hc,ht⟩ := hl
  refine ⟨continuous_const.mul hc,?_,fun _ _ => le_rfl⟩
  intro p t h
  have he (q : Dual 2) := ht id strictMono_id (fun _ => q) q tendsto_const_nhds
  have hq : U (t • p)=t*U p := tendsto_nhds_unique (he (t • p))
    (by
      refine ((he p).const_mul t).congr' (Eventually.of_forall fun j => ?_)
      exact (OC.pair_smul (ha j) (hb j) p h).symm)
  change leanAt s u v 0 * U (t • p) = _
  rw [hq,mul_left_comm]

def profile (hk : PR.Solid X₀) (hz : z∈interior X₀) (s u v : ℝ) (U : Dual 2 → ℝ)
    (x : Space 2) (V₁ : Dual 2 → ℝ) (r : ℝ) (ξ : Space 2) (y : ℝ) :=
  let l₀ := -((1+2*s)*r+variation (prof hk hz) V₁)/2
  ∫ ω, integrand hk hz s u v y U V₁ l₀ r x ξ ω ∂σ 2

def scores (hk : PR.Solid X₀) (hz : z∈interior X₀) (s u v : ℝ) (U : Dual 2 → ℝ)
    (x : Space 2) : Set ℝ :=
  {a | ∃ V₁ r ξ, Allowed hk hz s u v U x V₁ ∧
    a=objective s (profile hk hz s u v U x V₁ r ξ)}

def Trials (hk : PR.Solid X₀) (hz : z∈interior X₀) (s u v : ℝ) (F : ℕ → Space 2 → ℝ)
    (U : Dual 2 → ℝ) (x : Space 2) : Prop :=
  ∀ V₁, Allowed hk hz s u v U x V₁ → ∀ r ξ,
    Achieved s u v F r (profile hk hz s u v U x V₁ r ξ)

theorem Trials.best (ht : Trials hk hz s u v F U x)
    (hl : OC.Limit s u v F m o b₀ X₀ U) :
    (scores hk hz s u v U x).Nonempty ∧ 0≤sInf (scores hk hz s u v U x) ∧
    Upper s F (sInf (scores hk hz s u v U x)) := by
  have hn : (scores hk hz s u v U x).Nonempty :=
    ⟨_,_,0,0,basis hl hk hz x,rfl⟩
  refine ⟨hn,le_csInf hn ?_,?_⟩
  · rintro a ⟨V₁,r,ξ,ha,rfl⟩
    exact (ht V₁ ha r ξ).nonneg
  intro c hc
  obtain ⟨_,⟨V₁,r,ξ,ha,rfl⟩,hu⟩ := exists_lt_of_csInf_lt hn hc
  exact (ht V₁ ha r ξ).upper c hu
end Planar.PD
