import ICXResult
import IDEAngle
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICY
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p z x : Space n}
  {F R : Dir n → ℝ} {s c b ε : ℝ} {W : NJ.Edge n}

/-- The contact slope in the true radial coordinate xi. -/
def slope (n : ℕ) (s c : ℝ) (C : Set (Dir n)) (R : Dir n → ℝ) (ω : Dir n) :=
  (n:ℝ)/((n:ℝ)-1)*IDE.gamma n s c C R ω

theorem alpha_int (hi : Integrable R (σ n)) {C : Set (Dir n)} (hC : MeasurableSet C)
    (s c : ℝ) : Integrable (IDE.alpha n s c C R) (σ n) :=
  (hi.pos_part.mul_const _).sub ((IDE.parts hi hC).1.mul_const _)

theorem slope_int (hi : Integrable R (σ n)) {C : Set (Dir n)} (hC : MeasurableSet C)
    (s c : ℝ) : Integrable (slope n s c C R) (σ n) :=
  ((IDE.parts hi hC).2.1.mul_const _).neg.const_mul _

theorem alpha_factored (hk : PR.Solid K) (hz : 0∈interior K) (hf : ICX.Factored K R)
    (p : Space n) (s c : ℝ) :
    ICX.Factored K (IDE.alpha n s c (supportMask K p) R) := by
  obtain ⟨f,hm,he⟩ := hf
  let C := {l : Dual n | l p = 1}
  have hl : MeasurableSet C :=
    (isClosed_eq (ContinuousLinearMap.apply ℝ ℝ p).continuous continuous_const).measurableSet
  refine ⟨IDE.alpha n s c C f,?_,?_⟩
  · exact ((hm.max measurable_const).mul_const _).sub
      (((hm.neg.max measurable_const).indicator hl.compl).mul_const _)
  filter_upwards [mask_ae hk hz,he] with ω hν hω
  have h : nu K 0 ω ∈ C ↔ ω∈supportMask K p := hν p
  simp only [IDE.alpha,IDE.Npart,Set.indicator,mem_compl_iff,hω,h]

theorem slope_factored (hk : PR.Solid K) (hz : 0∈interior K) (hf : ICX.Factored K R)
    (p : Space n) (s c : ℝ) :
    ICX.Factored K (slope n s c (supportMask K p) R) := by
  obtain ⟨f,hm,he⟩ := hf
  let C := {l : Dual n | l p = 1}
  have hl : MeasurableSet C :=
    (isClosed_eq (ContinuousLinearMap.apply ℝ ℝ p).continuous continuous_const).measurableSet
  refine ⟨fun l => (n:ℝ)/((n:ℝ)-1)*IDE.gamma n s c C f l,?_,?_⟩
  · exact measurable_const.mul (((hm.neg.max measurable_const).indicator hl).mul_const _).neg
  filter_upwards [mask_ae hk hz,he] with ω hν hω
  have h : nu K 0 ω ∈ C ↔ ω∈supportMask K p := hν p
  simp only [slope,IDE.gamma,IDE.Zpart,Set.indicator,hω,h]

theorem profile_sign (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (R : Dir n → ℝ) (C : Set (Dir n)) (ω : Dir n) :
    (ω∈C → 0 ≤ IDE.alpha n s c C R ω) ∧ slope n s c C R ω ≤ 0 := by
  have h := IDE.admissible hn hs hc C R ω
  unfold IDE.Allowed at h
  unfold slope
  have ht : 0 < (n:ℝ)/((n:ℝ)-1) :=
    div_pos (by positivity) (sub_pos.mpr (by exact_mod_cast hn : (1:ℝ)<n))
  by_cases hw : ω∈C
  · rw [if_pos hw] at h
    exact ⟨fun _ => h.1,mul_nonpos_of_nonneg_of_nonpos ht.le h.2⟩
  rw [if_neg hw] at h
  exact ⟨fun hω => (hw hω).elim,by rw [h,mul_zero]⟩

end Planar.ICY
