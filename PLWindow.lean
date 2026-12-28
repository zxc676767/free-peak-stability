import PKMoments
import PJCone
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

theorem normal_one (K : Profile₂) : ∀ᵐ ω ∂σ 2, supVal K.body (normal K ω)=1 := by
  filter_upwards [K.ray,normal_ae K] with ω hr hn
  obtain ⟨y,hy,hv,hm⟩ := PF.support_max (LH.body (solid K)) (normal K ω)
  rw [hv]
  apply le_antisymm (hn.1.1 y hy)
  have hh := hm _ hr.2.1
  rw [map_smul,smul_eq_mul,hn.1.2] at hh
  exact hh

def extension (K : Profile₂) (f : Dual 2 → ℝ) (p : Dual 2) :=
  supVal K.body p * f ((supVal K.body p)⁻¹ • p)

variable {f : Dual 2 → ℝ}

theorem support_zero (K : Profile₂) : supVal K.body 0=0 := by
  obtain ⟨y,_,he,_⟩ := PF.support_max (LH.body (solid K)) 0
  rw [he]
  rfl

theorem support_nn (K : Profile₂) (q : Dual 2) : 0≤supVal K.body q := by
  by_cases hq : q=0
  · simp [hq,support_zero]
  exact (pos_support K hq).le

theorem extension_cont (K : Profile₂) (hf : Continuous f)
    (hb : ∀ p, f p ∈ Icc (0:ℝ) 1) : Continuous (extension K f) := by
  have hc := sup_cont K.hk
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h : p=0
  · have h₀ : supVal K.body p=0 := by simp [h,support_zero]
    rw [ContinuousAt,extension,h₀,zero_mul]
    have he := hc.tendsto p
    rw [h₀] at he
    refine squeeze_zero (fun q => ?_) (fun q => ?_) he
    · exact mul_nonneg (support_nn K q) (hb _).1
    exact mul_le_of_le_one_right (support_nn K q) (hb _).2
  exact hc.continuousAt.mul (hf.continuousAt.comp
    ((hc.continuousAt.inv₀ (pos_support K h).ne').smul continuousAt_id))

theorem extension_hom (K : Profile₂) (f : Dual 2 → ℝ) : PG.Hom (extension K f) := by
  intro p t ht
  rw [extension,extension,OC.sup_smul (solid K) _ ht,←mul_smul,mul_inv_rev,
    mul_assoc _ t⁻¹ t,inv_mul_cancel₀ ht.ne',mul_one,mul_assoc]

theorem extension_at (K : Profile₂) (f : Dual 2 → ℝ) :
    ∀ᵐ ω ∂σ 2, extension K f (normal K ω)=f (normal K ω) := by
  filter_upwards [normal_one K] with ω he
  simp [extension,he]
end Planar.PL
