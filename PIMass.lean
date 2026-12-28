import PIPoint
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PI
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {K : Profile₂} {s u v r l y : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x ξ : Space 2} {b V : Dual 2 → Space 2 → ℝ}
  {hk : PR.Solid X} {hz : z∈interior X}

theorem height_mass (K : Profile₂) (x : Space 2) :
    (∫ ω, PG.density K (height K x) ω ∂σ 2)=2*volume.real K.body := by
  have hh (ω : Dir 2) : PG.density K (height K x) ω =
      PG.density K (supVal K.body) ω - PG.density K (fun p => p x) ω := by
    simp only [PG.density,height_eq,mul_sub]
  simp_rw [hh]
  rw [integral_sub (density_int K (sup_cont K.hk)) (PG.coordinate K x)]
  change OD.variation K (supVal K.body)-OD.variation K (fun p => p x)=_
  rw [PF.variation_self,PF.variation_linear,sub_zero]

theorem scale_sweep (hu : Continuous U) (hh : PG.Hom U) (c : ℝ) :
    PE.Sweep (fun _ p _ => c*U p) (fun p _ => c*U p) := by
  refine PE.Sweep.fixed (continuous_const.mul (hu.comp continuous_fst)) ?_
    (fun _ => concaveOn_const _ convex_univ)
  intro p t ht x
  rw [hh p _ ht,mul_left_comm]

theorem adjust_sweep (K : Profile₂) (x : Space 2) (hu : Continuous U) (hh : PG.Hom U)
    (hv : PE.Sweep (fun _ => V) V) (s u v l : ℝ) :
    let b := adjust s u v K U x V l
    PE.Sweep (fun _ => b) b := by
  have hi := OP.center_body (OD.solid K) x
  exact (hv.add (scale_sweep hu hh (-leanAt s u v 0))).add
    (scale_sweep (sup_cont hi.compact) (fun p _ ht => OC.sup_smul hi p ht) l)

theorem adjust_mass (K : Profile₂) (x : Space 2) (hu : Continuous U)
    (hv : Continuous (Function.uncurry V)) (s u v l : ℝ) :
    (∫ ω, slope K (adjust s u v K U x V l) ω ∂σ 2) =
      PE.variation K V + (-leanAt s u v 0)*OD.variation K U + l*(2*volume.real K.body) := by
  have he (ω : Dir 2) : slope K (adjust s u v K U x V l) ω =
      (slope K V ω + (-leanAt s u v 0)*PG.density K U ω) +
      l*PG.density K (height K x) ω := by
    simp only [slope,PE.traceAt,adjust,PG.density]
    ring
  have hi := slope_int K hv
  have hj := (density_int K hu).const_mul (-leanAt s u v 0)
  have h₀ : Integrable (fun ω => slope K V ω + (-leanAt s u v 0)*PG.density K U ω) (σ 2) := hi.add hj
  simp_rw [he]
  rw [integral_add h₀ ((height_int K x).const_mul l),integral_add hi hj,
    integral_const_mul,integral_const_mul,height_mass]
  rfl

theorem adjust_admissible (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (ha : PE.Allowed hk hz s u v U x V) (r : ℝ) :
    let K := prof hk hz
    Admissible s K x (adjust s u v K U x V (bias s K V r)) r := by
  intro K
  have hu := hl.2.2.2.2.2.2.2.2.1
  refine ⟨adjust_sweep K x hu (PG.hom_of_limit hl) ha.1 _ _ _ _,?_,?_⟩
  · intro p hp
    have hx := ha.2 p hp
    rw [adjust,height_eq,← hp,sub_self,mul_zero,add_zero]
    linarith only [hx]
  have hm : OD.variation K U=0 := PG.mean_zero hs h hl hk hz
  have hn : volume.real K.body=1 := by
    change volume.real (center X z)=1
    rw [OP.center_vol]
    exact hl.2.2.2.2.2.2.1
  rw [adjust_mass K x hu (ha.1.cont 0),hm,hn,bias]
  ring

theorem candidate_allowed (hl : OC.Limit s u v F m o w X U)
    (ha : Admissible s (prof hk hz) x b r) :
    PE.Allowed hk hz s u v U x (candidate s u v U b) := by
  refine ⟨(scale_sweep hl.2.2.2.2.2.2.2.2.1 (PG.hom_of_limit hl) (leanAt s u v 0)).add
    ha.1,?_⟩
  exact fun p hp => le_add_of_nonneg_right (ha.2.1 p hp)

theorem bias_zero (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (ha : Admissible s (prof hk hz) x b r) :
    bias s (prof hk hz) (candidate s u v U b) r=0 := by
  let K := prof hk hz
  have hu := hl.2.2.2.2.2.2.2.2.1
  have hv := candidate_allowed hl ha
  have he := adjust_mass K x hu (hv.1.cont 0) s u v 0
  rw [adjust_candidate,ha.2.2,PG.mean_zero hs h hl hk hz] at he
  change -((1+2*s)*r+PE.variation K (candidate s u v U b))/2=0
  linarith only [he]

end Planar.PI
