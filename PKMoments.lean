import PKDual
import PKCenter
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PK
open JD Dimension NP NJ LD LY JS LU JGTV ND Ref LK LP NA OD PI
variable {K : Profile₂} {s u v r l y : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x ξ : Space 2} {b V : Dual 2 → Space 2 → ℝ}
  {hk : PR.Solid X} {hz : z∈interior X}
variable {l₀ : JD.Test Z} {B L : ℝ → ℝ} {a c : ℝ}

theorem pair_fit (hs : 0<1+((2:ℕ):ℝ)*s) (l₀ : JD.Test Z) (ha : Admissible s K x b r)
    (ξ : Space 2) :
    pair (PI.μ s) l₀ (fit s K x b r ξ) =
      r*(2*pivot s K x l₀)+(∫ ω, α s l₀ ω*PG.density K (fun p => p ξ) ω ∂σ 2)+
      ∫ ω, moment s l₀ ω*PI.slope K b ω ∂σ 2 := by
  let f := fun t : Z => PG.density K (height K x) t.1
  let g := fun t : Z => PG.density K (fun p => p ξ) t.1
  let q := fun t : Z => T s t.2 * PI.slope K b t.1
  have hq := LB.T_int (s:=s) (by push_cast at hs;exact hs)
  have hi := (product_int hs (height_int K x)).const_mul r
  have hj := product_int hs (PG.coordinate K ξ)
  have hk : Integrable q (PI.μ s) :=
    (ha.integrable.mul_prod hq).congr (Eventually.of_forall fun _ => mul_comm _ _)
  have he : pair (PI.μ s) l₀ (fit s K x b r ξ) =
      pair (PI.μ s) l₀ (fun t => r*f t)+pair (PI.μ s) l₀ g+pair (PI.μ s) l₀ q := by
    simp only [pair,fit,mul_add,f,g,q]
    rw [←integral_add (test_int l₀ hi) (test_int l₀ hj)]
    exact integral_add ((test_int l₀ hi).add (test_int l₀ hj)) (test_int l₀ hk)
  rw [he,scale_pair]
  unfold f g q
  rw [base_pair hs l₀ (height_int K x),base_pair hs l₀ (PG.coordinate K ξ),
    product_pair hs l₀ ha.integrable hq,pivot,moment]
  ring

theorem Polar.translation (hp : Polar s K x l₀) (hs : 0<1+((2:ℕ):ℝ)*s) (ξ : Space 2) :
    (∫ ω, α s l₀ ω*PG.density K (fun p => p ξ) ω ∂σ 2) = 0 := by
  have he (η : Space 2) : (∫ ω, α s l₀ ω*PG.density K (fun p => p η) ω ∂σ 2) ≤ 0 := by
    have hh := hp _ _ (zero s K x) η
    rw [pair_fit hs l₀ (zero s K x)] at hh
    simpa only [PI.slope,PE.traceAt,mul_zero,integral_zero,zero_mul,zero_add,add_zero] using hh
  have hh := he (-ξ)
  simp only [PG.density,map_neg,mul_neg,integral_neg,neg_nonpos] at hh
  exact le_antisymm (he _) hh

def excess (s : ℝ) (K : Profile₂) (x : Space 2) (l₀ : JD.Test Z) (ω : Dir 2) :=
  (1+2*s)/2*moment s l₀ ω-pivot s K x l₀

theorem moment_int (hs : 0<1+((2:ℕ):ℝ)*s) (l₀ : JD.Test Z) {f : Dir 2 → ℝ}
    (hf : Integrable f (σ 2)) : Integrable (fun ω => moment s l₀ ω*f ω) (σ 2) := by
  letI := LB.ν_prob (s:=s) (by push_cast at hs;exact hs)
  have hi := test_int l₀ (hf.mul_prod (LB.T_int (s:=s) (by push_cast at hs;exact hs)))
  refine hi.integral_prod_left.congr (Eventually.of_forall fun ω => ?_)
  simp only [mul_comm (f ω),←mul_assoc,integral_mul_const,moment,JD.Product.G]

theorem Polar.ineq (hp : Polar s K x l₀) (hs : 0<1+((2:ℕ):ℝ)*s)
    (ha : Admissible s K x b r) :
    (∫ ω, excess s K x l₀ ω*PI.slope K b ω ∂σ 2) ≤ 0 := by
  have hh := hp _ _ ha 0
  rw [pair_fit hs _ ha,hp.translation hs,add_zero] at hh
  simp only [excess,sub_mul,mul_assoc]
  rw [integral_sub ((moment_int hs l₀ ha.integrable).const_mul _) (ha.integrable.const_mul _),
    integral_const_mul,integral_const_mul,ha.2.2]
  have h₀ : 0<1+2*s := by push_cast at hs;exact hs
  linarith only [mul_nonpos_of_nonneg_of_nonpos h₀.le hh]

theorem Polar.all (hp : Polar s K x l₀) (hs : 0<1+((2:ℕ):ℝ)*s)
    (hb : PE.Sweep (fun _ => b) b)
    (hc : ∀ p : Dual 2, p x=supVal K.body p → 0≤b p x) :
    (∫ ω, excess s K x l₀ ω*PI.slope K b ω ∂σ 2) ≤ 0 := by
  have h₀ : 0<1+2*s := by push_cast at hs;exact hs
  apply hp.ineq hs (r:=(∫ ω, PI.slope K b ω ∂σ 2)/(-(1+2*s)))
  exact ⟨hb,hc,(mul_div_cancel₀ _ (neg_ne_zero.mpr h₀.ne')).symm⟩
end Planar.PK
