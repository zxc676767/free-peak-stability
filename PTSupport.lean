import PMResult
import PSBase
import PRateResult
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.PT
open Dimension NP NJ LD OD Ref
variable {s c : ℝ} {B L : ℝ → ℝ} {l₀ : JD.Test PI.Z}
  {K : Profile₂} {x : Space 2}


theorem shifted_int (hs : 0<1+((2:ℕ):ℝ)*s) (K : Profile₂) (x : Space 2)
    (l₀ : JD.Test PI.Z) (a : ℝ) :
    Integrable (fun ω => (K.r ω)^2*(PK.centered s K x l₀ ω-a)) (σ 2) := by
  have hi := (PM.radial_weight K).int
  refine (((PK.alpha_int hs l₀ hi).sub (hi.const_mul (PK.pivot s K x l₀))).sub
    (hi.const_mul a)).congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.sub_apply,PK.centered]
  ring

theorem excess_int (hs : 0<1+((2:ℕ):ℝ)*s) (K : Profile₂) (x : Space 2)
    (l₀ : JD.Test PI.Z) :
    Integrable (fun ω => PK.excess s K x l₀ ω*(K.r ω)^2) (σ 2) := by
  have hi := (PM.radial_weight K).int
  refine (((PK.moment_int hs l₀ hi).const_mul ((1+2*s)/2)).sub
    (hi.const_mul (PK.pivot s K x l₀))).congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.sub_apply,PK.excess]
  ring

theorem support_bounds (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L)
    (hv : volume.real K.body=1) (hx : x∈K.body)
    (hc : PK.pivot s K x l₀∈Ioo (-1:ℝ) 1)
    (hall : ∀ A : Set (Dual 2), MeasurableSet A →
      (∫ ω in LD.normal K ⁻¹' A, PK.excess s K x l₀ ω*(K.r ω)^2 ∂σ 2)≤0)
    (hpos : ∀ A : Set (Dual 2), MeasurableSet A → A ⊆ {p | 0<PI.height K x p} →
      0≤(∫ ω in LD.normal K ⁻¹' A, PK.excess s K x l₀ ω*(K.r ω)^2 ∂σ 2)) :
    ∀ᵐ ω ∂σ 2, PM.average K (PK.centered s K x l₀) ω≤B (PK.pivot s K x l₀) ∧
      (0<PI.height K x (LD.normal K ω) →
        -B (-PK.pivot s K x l₀) ≤ PM.average K (PK.centered s K x l₀) ω) := by
  let c := PK.pivot s K x l₀
  have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.2,by unfold c;linarith only [hc.1]⟩
  have hm := (PS.center_meas hs K x l₀).aemeasurable (μ:=σ 2)
  have hb := PS.center_bound hs hv hx l₀
  have he := excess_int hs K x l₀
  have hB : MeasurableSet {p | 0<PI.height K x p} :=
    measurableSet_lt measurable_const (sup_cont (OP.center_body (OD.solid K) x).compact).measurable
  apply Eventually.and
  · apply PM.upper K hm hb
    obtain ⟨t,ht,hi⟩ := PRate.two_signs hs hq hc
    intro A hA
    refine le_trans (integral_mono (shifted_int hs K x l₀ _).integrableOn
      (he.const_mul t).integrableOn ?_) ?_
    · intro ω
      have h := mul_le_mul_of_nonneg_left (hi l₀ ω).1 (sq_nonneg (K.r ω))
      simp only [PK.centered,PK.excess]
      linarith only [h]
    rw [integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (hall A hA)
  apply PM.lower_on K hm hb hB
  obtain ⟨t,ht,hi⟩ := PRate.two_signs hs hq hc'
  intro A hA hsub
  refine le_trans ?_ (integral_mono (he.const_mul t).integrableOn
    (shifted_int hs K x l₀ _).integrableOn ?_)
  · rw [integral_const_mul]
    exact mul_nonneg ht.le (hpos A hA hsub)
  intro ω
  have h := mul_le_mul_of_nonneg_left (hi l₀ ω).2 (sq_nonneg (K.r ω))
  simp only [PK.centered,PK.excess]
  unfold c at h
  linarith only [h]

end Planar.PT