import LDField
import PGAngular
import PGBalance
import PFResult
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PG
open Dimension NP KG KL.Plane OA OC LP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b w : Ω → ℝ} {e : E ≃L[ℝ] Space 2} {R : ℝ} {U : Dual 2 → ℝ}
open LD NJ LY OD
variable {G : Profile₂} {X A : Set (Space 2)} {z x : Space 2}
  {M : LP.Data (σ 2)} {b₀ : Dir 2 → ℝ}

def density (G : Profile₂) (U : Dual 2 → ℝ) (ω : Dir 2) := (G.r ω)^2*U (normal G ω)
def Chart (G : Profile₂) (e : E ≃L[ℝ] Space 2) (M : LP.Data (σ 2)) : Prop :=
  ∀ U, Hom U → angular M e U =ᵐ[σ 2] density G U

theorem coordinate (G : Profile₂) (x : Space 2) :
    Integrable (density G (fun p => p x)) (σ 2) := by
  refine (correction_int G 0 x).congr (Eventually.of_forall fun ω => ?_)
  simp [correction,density,Space]

theorem representation (G : Profile₂) (e : E ≃L[ℝ] Space 2) :
    ∃ M : LP.Data (σ 2), Chart G e M := by
  have h (x : Space 2) := (coordinate G x).aemeasurable
  let a := h (e (1,0))
  let b := h (e (0,1))
  let d : Axis (σ 2) := ⟨_,_,a.measurable_mk,b.measurable_mk,
    (coordinate G _).congr a.ae_eq_mk,(coordinate G _).congr b.ae_eq_mk⟩
  refine ⟨data d,?_⟩
  intro U hU
  filter_upwards [a.ae_eq_mk,b.ae_eq_mk,G.ray] with ω ha hb hr
  have ht : 0 < (G.r ω)^2 := pow_pos hr.1 _
  exact (angular_eq d hU (p:=(G.r ω)^2 • normal G ω) ha.symm hb.symm).trans (hU _ _ ht)

theorem Chart.balanced (h : Chart G e M) (hw : Weight (σ 2) b₀ R)
    (hb : ∀ y, (∫ ω, b₀ ω*density G (fun p => p y) ω ∂σ 2)=0) : M.balanced b₀ := by
  apply balance (e:=e) M hw
  intro y
  rw [←hb y]
  apply integral_congr_ae
  filter_upwards [h (fun p => p y) (fun _ _ _ => rfl)] with ω he
  exact congrArg (b₀ ω * ·) he

theorem Chart.support (h : Chart G e M) (ha : LH.Body A) :
    M.obs (e ⁻¹' A) =ᵐ[σ 2] density G (supVal A) := by
  rw [←angular_support M e ha]
  exact h _ fun p _ ht => PF.support_smul ha p ht.le

theorem translated (X : Set (Space 2)) (x : Space 2) : center X x=move x X := by
  rw [center_eq,move]
  simp only [sub_eq_add_neg,add_comm (-x)]

theorem Chart.surface {hk : PR.Solid X} {hz : z∈interior X}
    (h : Chart (prof hk hz) e M) (x : Space 2) : M.surface e (center X x) := by
  constructor
  · apply h.balanced (R:=1)
    · exact ⟨aestronglyMeasurable_const,Eventually.of_forall fun _ => ⟨zero_le_one,le_rfl⟩⟩
    intro y
    simp only [one_mul]
    exact PF.variation_linear _ y
  intro A ha
  rw [integral_congr_ae (h.support ha),translated,move_mixed,LH.symm A X]
  exact (PF.variation_mixed hk hz ha).symm
end Planar.PG
