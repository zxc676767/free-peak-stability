import ICXResult
import OPNudge
import OPNormalL2
import YKNormal
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICY
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p z x : Space n}
  {F R : Dir n → ℝ} {s c b ε : ℝ} {W : NJ.Edge n}

/-- The unweighted residual before applying the radial-power density. -/
def raw (K : Set (Space n)) (F : Dir n → ℝ) (b : ℝ) (x : Space n) (ω : Dir n) :=
  F ω - (b + nu K 0 ω x)

theorem residual_eq (K : Set (Space n)) (F : Dir n → ℝ) (b : ℝ) (x : Space n) (ω : Dir n) :
    YJ.residual K F b x ω = OP.power K ω * raw K F b x ω := rfl

theorem raw_factored (hf : ICX.Factored K F) (b : ℝ) (x : Space n) :
    ICX.Factored K (raw K F b x) := by
  obtain ⟨f,hm,he⟩ := hf
  refine ⟨fun l => f l - (b + l x),hm.sub (measurable_const.add
    (ContinuousLinearMap.apply ℝ ℝ x).continuous.measurable),?_⟩
  filter_upwards [he] with ω hω
  exact congrArg (fun t => t - (b + nu K 0 ω x)) hω

theorem raw_int (hn : 0<n) (hk : PR.Solid K) (hz : 0∈interior K)
    (hi : Integrable F (σ n)) (b : ℝ) (x : Space n) :
    Integrable (raw K F b x) (σ n) := by
  letI : NeZero n := ⟨hn.ne'⟩
  exact hi.sub ((YK.move_mem hk hz b x).integrable (by norm_num))

/-- The factor produced before translation still represents the normal
component after the radial chart has been recentered. -/
theorem component_factored (hk : PR.Solid K) (hz : z∈interior K) (hf : OP.Factored K z W) :
    ICX.Factored (NJ.center K z) (OP.component K z W) := by
  obtain ⟨f,hm,_,he⟩ := hf
  refine ⟨f,hm,?_⟩
  filter_upwards [he,OP.centered_nu hk hz] with ω hω hν
  rw [hν,hω]
  rfl

theorem component_int (hf : OP.Factored K z W) : Integrable (OP.component K z W) (σ n) := by
  obtain ⟨f,hm,hi,he⟩ := hf
  have h := (memLp_map_measure_iff hm.aestronglyMeasurable (nu_meas K z)).mp hi
  exact (h.integrable (by norm_num)).congr he

theorem component_approx (hk : PR.Solid K) (hz : z∈interior K) (hf : OP.Factored K z W)
    (he : 0<ε) :
    ∃ D : Dual n → ℝ, Continuous D ∧
      Integrable (fun ω => D (nu (NJ.center K z) 0 ω)) (σ n) ∧
      (∫ ω, |OP.component K z W ω - D (nu (NJ.center K z) 0 ω)| ∂σ n) < ε :=
  ICX.approx (component_int hf) (component_factored hk hz hf) he

end Planar.ICY
