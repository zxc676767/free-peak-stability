import PIBase
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PI
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {K : Profile₂} {s u v r l y : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x ξ : Space 2} {b V : Dual 2 → Space 2 → ℝ}
  {hk : PR.Solid X} {hz : z∈interior X}

theorem slope_int (K : Profile₂) (hb : Continuous (Function.uncurry b)) :
    Integrable (slope K b) (σ 2) := by
  obtain ⟨M,hM,h⟩ := profile_bound K
  obtain ⟨_,hk⟩ := (h (fun _ => K) (by simp [closeTo])).exists
  obtain ⟨C,hC⟩ := ((bodyPolar_compact K.hi).prod K.hk).exists_bound_of_continuousOn
    hb.continuousOn
  have hm : AEMeasurable (fun ω : Dir 2 => K.r ω • ω.1) (σ 2) :=
    (rad_meas K).smul measurable_subtype_coe.aemeasurable
  have he : AEMeasurable (PE.traceAt K b) (σ 2) :=
    hb.measurable.comp_aemeasurable ((norm_meas K).prodMk hm)
  refine (integrable_const (M^2*C)).mono' (((rad_meas K).pow_const 2).mul he).aestronglyMeasurable ?_
  filter_upwards [hk,K.ray,normal_ae K] with ω hw hr hn
  have hh : ‖PE.traceAt K b ω‖ ≤ C := hC ⟨_,_⟩ ⟨hn.1.1,hr.2.1⟩
  rw [Real.norm_eq_abs] at hh
  rw [slope,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (pow_le_pow_left₀ hr.1.le hw.1 2) hh (abs_nonneg _) (sq_nonneg _)

theorem density_int (K : Profile₂) (hu : Continuous U) :
    Integrable (PG.density K U) (σ 2) :=
  slope_int K (b:=fun p _ => U p) (hu.comp continuous_fst)

theorem height_int (K : Profile₂) (x : Space 2) :
    Integrable (PG.density K (height K x)) (σ 2) :=
  density_int K (sup_cont (OP.center_body (OD.solid K) x).compact)

theorem product_int (hs : 0<1+((2:ℕ):ℝ)*s) {f : Dir 2 → ℝ} (hf : Integrable f (σ 2)) :
    Integrable (fun t : Z => f t.1) (μ s) := by
  letI := LB.ν_prob (s:=s) (by push_cast at hs;exact hs)
  simpa only [mul_one] using hf.mul_prod (integrable_const (μ:=LB.ν s) (1:ℝ))

theorem signal_int (hs : 0<1+((2:ℕ):ℝ)*s) (K : Profile₂) (hu : Continuous U) (u v : ℝ) :
    Integrable (signal s u v K U) (μ s) :=
  (product_int hs (density_int K hu)).const_mul _

theorem fit_int (hs : 0<1+((2:ℕ):ℝ)*s) (K : Profile₂) (x : Space 2)
    (hb : Continuous (Function.uncurry b)) (r : ℝ) (ξ : Space 2) :
    Integrable (fit s K x b r ξ) (μ s) := by
  have h₁ := product_int hs (((height_int K x).const_mul r).add (PG.coordinate K ξ))
  have h₂ := (slope_int K hb).mul_prod (LB.T_int (s:=s) (by push_cast at hs;exact hs))
  exact (h₁.add h₂).congr (Eventually.of_forall fun t => by
    simp only [fit,Pi.add_apply,mul_comm (slope K b t.1)])

theorem Admissible.integrable (ha : Admissible s K x b r) :
    Integrable (slope K b) (σ 2) := slope_int K (ha.1.cont 0)

theorem Admissible.fit_int (ha : Admissible s K x b r) (hs : 0<1+((2:ℕ):ℝ)*s)
    (ξ : Space 2) : Integrable (fit s K x b r ξ) (μ s) :=
  PI.fit_int hs K x (ha.1.cont 0) r ξ

end Planar.PI
