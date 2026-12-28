import PIIntegrable
import PKCone
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PK
open JD Dimension NP NJ LD LY JS LU JGTV ND Ref LK LP NA OD PI
variable {K : Profile₂} {s u v r l y : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x ξ : Space 2} {b V : Dual 2 → Space 2 → ℝ}
  {hk : PR.Solid X} {hz : z∈interior X}

theorem zero (s : ℝ) (K : Profile₂) (x : Space 2) :
    Admissible s K x (fun _ _ => 0) 0 := by
  refine ⟨PE.Sweep.fixed continuous_const (fun _ _ _ _ => by simp)
    (fun _ => concaveOn_const _ convex_univ),fun _ _ => le_rfl,?_⟩
  simp [PI.slope,PE.traceAt]

theorem sum (ha : Admissible s K x b r) (hb : Admissible s K x V l) :
    Admissible s K x (fun p y => b p y + V p y) (r+l) := by
  refine ⟨ha.1.add hb.1,fun p hp => add_nonneg (ha.2.1 p hp) (hb.2.1 p hp),?_⟩
  have he : PI.slope K (fun p y => b p y+V p y) = fun ω => PI.slope K b ω+PI.slope K V ω := by
    funext ω
    simp [PI.slope,PE.traceAt,mul_add]
  rw [he,integral_add ha.integrable hb.integrable,ha.2.2,hb.2.2,mul_add]

theorem scale (ha : Admissible s K x b r) {t : ℝ} (ht : 0≤t) :
    Admissible s K x (fun p y => t*b p y) (t*r) := by
  refine ⟨PE.Sweep.fixed (continuous_const.mul (ha.1.cont 0)) ?_ ?_,
    fun p hp => mul_nonneg ht (ha.2.1 p hp),?_⟩
  · intro p u hu y
    rw [show b (u • p) y=u*b p y from ha.1.hom 0 p u hu y,mul_left_comm]
  · exact fun p => (ha.1.conc 0 p).smul ht
  have he : PI.slope K (fun p y => t*b p y) = fun ω => t*PI.slope K b ω := by
    funext ω
    simp only [PI.slope,PE.traceAt,mul_left_comm t]
  rw [he,integral_const_mul,ha.2.2,mul_left_comm]

def family (s : ℝ) (K : Profile₂) (x : Space 2) : Set (Z → ℝ) :=
  {f | ∃ b r ξ, Admissible s K x b r ∧ f=fit s K x b r ξ}

theorem cone (hs : 0<1+((2:ℕ):ℝ)*s) (K : Profile₂) (x : Space 2) :
    Cone (PI.μ s) (family s K x) := by
  constructor
  · rintro _ ⟨_,_,ξ,ha,rfl⟩
    exact ha.fit_int hs ξ
  · refine ⟨_,_,0,zero s K x,?_⟩
    funext t
    simp [fit,PG.density,PI.slope,PE.traceAt]
  · rintro _ ⟨b,r,ξ,ha,rfl⟩ _ ⟨V,l,η,hb,rfl⟩
    refine ⟨_,_,ξ+η,sum ha hb,?_⟩
    funext t
    simp only [Pi.add_apply,fit,PI.slope,PE.traceAt,PG.density,map_add]
    ring
  rintro _ ⟨b,r,ξ,ha,rfl⟩ l hl
  refine ⟨_,_,l • ξ,scale ha hl,?_⟩
  funext t
  simp only [Pi.smul_apply,fit,PI.slope,PE.traceAt,PG.density,map_smul,smul_eq_mul]
  ring
end Planar.PK
