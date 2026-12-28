import PSBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace Planar.PS
open Dimension NP NJ LD LY JS LU JGTV ND Ref LK LP NA OD
variable {G : Profile₂} {s u v p g k : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x : Space 2} {l₀ : JD.Test PI.Z}
  {hk : PR.Solid X} {hz : z∈interior X}

theorem translated (hs : 0<1+((2:ℕ):ℝ)*s)
    (hv : volume.real G.body=1) (hx : x∈G.body) (hp : PK.Polar s G x l₀) (y : Space 2) :
    (∫ ω, PM.average G (PK.centered s G x l₀) ω * PG.density G (fun p => p y) ω ∂σ 2)=0 := by
  have hq : Continuous (fun p : Dual 2 => p y) := by fun_prop
  have hz : (∫ ω, PG.density G (fun p => p y) ω ∂σ 2)=0 := PF.variation_linear G y
  rw [PM.preserve G (center_meas hs G x l₀).aemeasurable (center_bound hs hv hx l₀) hq,
    PK.center_pair hs l₀ _ _ (PG.coordinate G y),hp.translation hs,hz,mul_zero,sub_zero]

theorem mass (hs : 0<1+((2:ℕ):ℝ)*s)
    (hv : volume.real G.body=1) (hx : x∈G.body) (l₀ : JD.Test PI.Z) :
    (∫ ω, PM.average G (PK.centered s G x l₀) ω * PG.density G (PI.height G x) ω ∂σ 2)=0 := by
  have hq : Continuous (PI.height G x) := sup_cont (OP.center_body (OD.solid G) x).compact
  rw [PM.preserve G (center_meas hs G x l₀).aemeasurable (center_bound hs hv hx l₀) hq,
    PK.center_pair hs l₀ _ _ (PI.height_int G x),PI.height_mass,hv,PK.pivot]
  ring

theorem pressure (hs : 0<1+((2:ℕ):ℝ)*s)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X)
    (hx : x∈(prof hk hz).body) (hp : PK.Polar s (prof hk hz) x l₀)
    (hr : ∀ᵐ ω ∂σ 2, PM.average (prof hk hz) (PK.centered s (prof hk hz) x l₀) ω∈Icc (-g) p)
    (ht : ∀ᵐ ω ∂σ 2, 0<PI.height (prof hk hz) x (normal (prof hk hz) ω) →
      -k≤PM.average (prof hk hz) (PK.centered s (prof hk hz) x l₀) ω) :
    PG.Pressure (prof hk hz) (center X (z+x))
      (PM.average (prof hk hz) (PK.centered s (prof hk hz) x l₀)) p g k := by
  have hv := unit_vol hl hk hz
  refine ⟨(PM.meas _ _).aestronglyMeasurable,hr,translated hs hv hx hp,?_,?_⟩
  · rw [← PI.height_center hk hz x]
    exact mass hs hv hx l₀
  rw [← PI.height_center hk hz x]
  filter_upwards [ht] with ω hω
  intro hpos
  exact hω (pos_of_mul_pos_right hpos (sq_nonneg _))

theorem value_eq (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X)
    (hx : x∈(prof hk hz).body) (l₀ : JD.Test PI.Z) :
    PG.value s u v (prof hk hz) U (PM.average (prof hk hz) (PK.centered s (prof hk hz) x l₀)) =
      PG.value s u v (prof hk hz) U (PK.α s l₀) := by
  rw [← PK.center_value hs h hl hk hz x l₀,PG.value,PG.value,
    PM.preserve _ (center_meas hs _ x l₀).aemeasurable
      (center_bound hs (unit_vol hl hk hz) hx l₀) hl.2.2.2.2.2.2.2.2.1]

end Planar.PS
