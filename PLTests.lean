import PLField
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PL
open PK JD Dimension NP NJ LD LY JS LU JGTV ND Ref LK LP NA OD PI
variable {K : Profile₂} {s u v r l y : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x ξ : Space 2} {b V : Dual 2 → Space 2 → ℝ}
  {hk : PR.Solid X} {hz : z∈interior X}
variable {l₀ : JD.Test Z} {B L : ℝ → ℝ} {a c : ℝ}
variable {A C : Set (Dual 2)} {p : Dual 2}

theorem upper (hp : PK.Polar s K x l₀) (hs : 0<1+((2:ℕ):ℝ)*s)
    (A : Set (Dual 2)) (ha : MeasurableSet A) :
    (∫ ω in normal K ⁻¹' A, excess s K x l₀ ω*(K.r ω)^2 ∂σ 2)≤0 := by
  simpa only [mul_one] using local_field hp hs ha isClosed_empty (empty_disjoint _)
    (φ:=fun _ => 1) continuous_const (concaveOn_const _ convex_univ) (Or.inl zero_le_one)

theorem lower (hp : PK.Polar s K x l₀) (hs : 0<1+((2:ℕ):ℝ)*s)
    (A : Set (Dual 2)) (ha : MeasurableSet A) (ht : A⊆{p | 0<PI.height K x p}) :
    0≤(∫ ω in normal K ⁻¹' A, excess s K x l₀ ω*(K.r ω)^2 ∂σ 2) := by
  let C := {p : Dual 2 | p x=supVal K.body p}
  have hc : IsClosed C := isClosed_eq (ContinuousLinearMap.apply ℝ ℝ x).continuous (sup_cont K.hk)
  have hd : Disjoint C A := by
    apply disjoint_left.mpr
    intro p he hu
    have hh : 0<PI.height K x p := ht hu
    rw [height_eq,show p x=supVal K.body p from he,sub_self] at hh
    exact lt_irrefl _ hh
  simpa only [mul_neg,mul_one,integral_neg,neg_nonpos] using local_field hp hs ha hc hd
    (φ:=fun _ => -1) continuous_const (concaveOn_const _ convex_univ) (Or.inr fun _ he => he)

theorem wall (hp : PK.Polar s K x l₀) (hs : 0<1+((2:ℕ):ℝ)*s)
    (p q : Dual 2) (A B : ℝ) :
    0≤(∫ ω in normal K ⁻¹' {p},
      excess s K x l₀ ω*((K.r ω)^2*PE.axis q x A B (PJ.location K ω)) ∂σ 2) := by
  have hf : Continuous (fun y => -PE.axis q x A B y) := by unfold PE.axis; fun_prop
  have he : 0≤-PE.axis q x A B x := by simp [PE.axis]
  simpa only [Pi.neg_apply,mul_neg,integral_neg,neg_nonpos] using
    local_field hp hs (measurableSet_singleton p) isClosed_empty (empty_disjoint _) hf
      (PE.axis_convex q x A B).neg (Or.inl he)
end Planar.PL
