import PKTensor
import PIIntegrable
import PGResult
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

theorem scale_pair (s : ℝ) (l₀ : JD.Test Z) (f : Z → ℝ) (r : ℝ) :
    pair (PI.μ s) l₀ (fun t => r*f t) = r*pair (PI.μ s) l₀ f := by
  rw [pair,pair,←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)

theorem shift (h : Roots 2 s u v) :
    shiftAt s u v 0 = 2 / OC.width s u v := by
  have hu := T_pos s h.lo
  have hv := T_pos s (h.lo.trans h.hi)
  have hh := sub_pos.mpr (T_strict s h.hi)
  simp only [shiftAt,OC.width,LA.w,add_zero]
  have he : (T s u)⁻¹ - (T s v)⁻¹ = (T s v-T s u)/(T s u*T s v) := by
    field_simp
  rw [he,div_div_eq_mul_div]
  ring

theorem value_eq (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X)
    (l₀ : JD.Test Z) :
    (1+2*s)/4*pair (PI.μ s) l₀ (signal s u v (prof hk hz) U) =
      (1+2*s)/2 * PG.value s u v (prof hk hz) U (α s l₀) := by
  have hu := hl.2.2.2.2.2.2.2.2.1
  unfold signal
  rw [scale_pair,base_pair hs l₀ (density_int _ hu),shift h,PG.value]
  ring

def centered (s : ℝ) (K : Profile₂) (x : Space 2) (l₀ : JD.Test Z) (ω : Dir 2) :=
  α s l₀ ω-pivot s K x l₀

theorem alpha_int (hs : 0<1+((2:ℕ):ℝ)*s) (l₀ : JD.Test Z) {f : Dir 2 → ℝ}
    (hf : Integrable f (σ 2)) : Integrable (fun ω => α s l₀ ω*f ω) (σ 2) := by
  letI := LB.ν_prob (s:=s) (by push_cast at hs;exact hs)
  have hi := test_int l₀ (product_int hs hf)
  unfold PI.μ at hi
  refine hi.integral_prod_left.congr (Eventually.of_forall fun ω => ?_)
  simp only [integral_mul_const,α,JD.Product.alpha]

theorem center_pair (hs : 0<1+((2:ℕ):ℝ)*s) (l₀ : JD.Test Z) {f : Dir 2 → ℝ}
    (K : Profile₂) (x : Space 2) (hf : Integrable f (σ 2)) :
    (∫ ω, centered s K x l₀ ω*f ω ∂σ 2) =
      (∫ ω, α s l₀ ω*f ω ∂σ 2)-pivot s K x l₀*(∫ ω, f ω ∂σ 2) := by
  simp only [centered,sub_mul]
  rw [integral_sub (alpha_int hs l₀ hf) (hf.const_mul _),integral_const_mul]

theorem center_value (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X)
    (x : Space 2) (l₀ : JD.Test Z) :
    PG.value s u v (prof hk hz) U (centered s (prof hk hz) x l₀) =
      PG.value s u v (prof hk hz) U (α s l₀) := by
  have hu := hl.2.2.2.2.2.2.2.2.1
  have he : (∫ ω, PG.density (prof hk hz) U ω ∂σ 2)=0 := PG.mean_zero hs h hl hk hz
  rw [PG.value,PG.value,center_pair hs l₀ _ _ (density_int _ hu),he,mul_zero,sub_zero]
end Planar.PK
