import PETrial
import PDResult
import PEWindow
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PE
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {s u v y : ℝ} {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap}
  {o b₀ : ℕ → Space 2} {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}

open PD
variable {V₁ : Dual 2 → Space 2 → ℝ} {x ξ : Space 2} {hk : PR.Solid X₀} {hz : z∈interior X₀}

def Allowed (hk : PR.Solid X₀) (hz : z∈interior X₀) (s u v : ℝ) (U : Dual 2 → ℝ)
    (x : Space 2) (V₁ : Dual 2 → Space 2 → ℝ) : Prop :=
  Sweep (fun _ => V₁) V₁ ∧
    (∀ p : Dual 2, p x=supVal (prof hk hz).body p → leanAt s u v 0*U p≤V₁ p x)

theorem lift {W : Dual 2 → ℝ} (ha : PD.Allowed hk hz s u v U x W) :
    Allowed hk hz s u v U x (fun p _ => W p) := ⟨.lift ha.sweep,ha.2.2⟩

theorem Allowed.add_wall (ha : Allowed hk hz s u v U x V₁)
    (n q : Dual 2) (A B ε : ℝ) {c d : ℝ} (hc : 0≤c) (hd : d≤0) :
    Allowed hk hz s u v U x (fun p y => V₁ p y+wallTerm n q x A B c d ε p y) :=
  ⟨ha.1.add (wall_sweep n q x A B c ε hd),fun p hp =>
    (ha.2 p hp).trans (le_add_of_nonneg_right (wall_contact n q x A B d ε hc p))⟩

def profile (hk : PR.Solid X₀) (hz : z∈interior X₀) (s u v : ℝ) (U : Dual 2 → ℝ)
    (x : Space 2) (V₁ : Dual 2 → Space 2 → ℝ) (r : ℝ) (ξ : Space 2) (y : ℝ) :=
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
    ⟨_,_,0,0,lift (PD.basis hl hk hz x),rfl⟩
  refine ⟨hn,le_csInf hn ?_,?_⟩
  · rintro a ⟨V₁,r,ξ,ha,rfl⟩
    exact (ht V₁ ha r ξ).nonneg
  intro c hc
  obtain ⟨_,⟨V₁,r,ξ,ha,rfl⟩,hu⟩ := exists_lt_of_csInf_lt hn hc
  exact (ht V₁ ha r ξ).upper c hu

theorem score_le (ht : Trials hk hz s u v F U x) (hl : OC.Limit s u v F m o b₀ X₀ U) :
    sInf (scores hk hz s u v U x) ≤ sInf (PD.scores hk hz s u v U x) := by
  have hn : (PD.scores hk hz s u v U x).Nonempty := ⟨_,_,0,0,PD.basis hl hk hz x,rfl⟩
  have hb : BddBelow (scores hk hz s u v U x) := by
    refine ⟨0,?_⟩
    rintro _ ⟨V₁,r,ξ,ha,rfl⟩
    exact (ht V₁ ha r ξ).nonneg
  apply le_csInf hn
  rintro _ ⟨W,r,ξ,ha,rfl⟩
  exact csInf_le hb ⟨_,r,ξ,lift ha,rfl⟩

theorem trials (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    {x : Space 2} (hx : Tendsto (foot s u v F o b₀ z) atTop (𝓝 x))
    (hm : FlatMid s u v F m o) :
    Trials hk hz s u v F U x := by
  intro V₁ ha r ξ
  have hc : ∀ j, PR.Solid (middle F m o u v j) :=
    fun j => solid_mid (hl.2.2.1 j) (hl.2.2.2.1 j)
  exact trial hs h hl hk hz hc ha.1 hx hm ha.2 r ξ

theorem extract (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) :
    ∃ (k : ℕ → ℕ) (m : ℕ → planeMap) (o w : ℕ → Space 2) (X₀ : Set (Space 2))
      (U : Dual 2 → ℝ), StrictMono k ∧ OC.Limit s u v (F ∘ k) m o w X₀ U ∧
      FlatMid s u v (F ∘ k) m o ∧
      ∃ (hk : PR.Solid X₀) (z : Space 2) (hz : z∈interior X₀),
        ∃ x∈(prof hk hz).body, Tendsto (foot s u v (F ∘ k) o w z) atTop (𝓝 x) ∧
          Trials hk hz s u v (F ∘ k) U x ∧ (scores hk hz s u v U x).Nonempty ∧
          0≤sInf (scores hk hz s u v U x) ∧ Upper s (F ∘ k) (sInf (scores hk hz s u v U x)) := by
  obtain ⟨k,m,o,w,X,U,hk,hl,hm,hK,z,hz,x,hx,ht⟩ := flat_extract hs h hf
  have ha := trials hs h hl hK hz ht hm
  exact ⟨k,m,o,w,X,U,hk,hl,hm,hK,z,hz,x,hx,ht,ha,ha.best hl⟩
end Planar.PE
