import XRGeometry

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XR
open Dimension ND Ref BP BL PR LB LB.Patch
variable {A : Set KG.E} {S : KG.Profile A}
  {s c u t γ η L r B D d β H ρ α δ v p : ℝ} {F : Set E}
  {z x : E} {f : ℝ → E} {m : ℝ → ℝ} {Q : ℝ → Set ℝ} {U V : ℝ → ℝ}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

theorem scaled (hg : 0<γ) (hcut : B*γ ≤ L*(r*t)) {a : ℝ} (ha : |a|≤B) :
    -(L*(r*t)) ≤ γ*a ∧ γ*a ≤ L*(r*t) := by
  rw [← abs_le,abs_mul,abs_of_pos hg,mul_comm]
  exact (mul_le_mul_of_nonneg_right ha hg.le).trans hcut

theorem vertical_margin (H : Fine S δ L) {y : ℝ} (hy : y ∈ Icc (-L) L) :
    |rise S * y| ≤ δ-L ∧ L ≤ δ := by
  have hh := (mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg (rise S)))
  rw [abs_mul]
  constructor
  · linarith only [H.tilt,hh]
  linarith only [H.tilt,mul_nonneg (abs_nonneg (rise S)) H.pos.le]

theorem valid_left (h : Anchored S) (H : Fine S δ L) (M : Control S B η z)
    (hg : 0<γ) (hr : r ∈ Ioc (0:ℝ) 1) :
    Valid A γ η z (bottom (1-(S.hi 0-δ))) B (z 0) L r := by
  refine ⟨by unfold bottom;fun_prop,M.near,?_⟩
  intro t ht hcut y hy
  have hr' := mul_pos hr.1 ht
  have htr := mul_le_of_le_one_left ht.le hr.2
  have hu : 0<t-γ*η := by
    linarith only [htr,mul_lt_of_lt_one_left hr' H.unit,(scaled hg hcut M.height).2]
  have h₀ : -(γ*z 0/(r*t)) ≤ y ↔ 0 ≤ γ*z 0 + (r*t)*y := by
    rw [← neg_div,div_le_iff₀ hr']
    constructor <;> intro HH <;> linarith only [HH]
  rw [h₀]
  constructor
  · intro hh
    exact (model_strip h hh).1
  intro hx
  apply chord_model h hg.le hu
  · refine ⟨hx,?_⟩
    change γ*z 0 + (r*t)*y ≤ _
    have hh := (scaled hg hcut M.far).1
    unfold far at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hy.2 hr'.le,
      mul_le_mul_of_nonneg_right H.width.le hr'.le,mul_le_mul_of_nonneg_left htr S.pos.le]
  change γ*z 1 + (r*t)*(1-(1-(S.hi 0-δ))) ∈
    Icc 0 (S.hi 0*(t-γ*η)+rise S*(γ*z 0+(r*t)*y))
  have hv := vertical_margin H hy
  constructor
  · linarith only [(scaled hg hcut M.lower).1,
      mul_le_mul_of_nonneg_left (show L≤S.hi 0-δ by linarith only [hv.2,H.low]) hr'.le]
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp hv.1).1 hr'.le
  have ht₀ : 0≤S.hi 0 := by linarith only [H.small,H.low]
  linarith only [hh,(scaled hg hcut M.upper).2,mul_le_mul_of_nonneg_left htr ht₀]

def across (S : KG.Profile A) (q y : ℝ) := point (S.width-y) q

theorem valid_right (h : Anchored S) (H : Fine S δ L) (M : Control S B η z)
    (hg : 0<γ) {q : ℝ} (hq : q ∈ Icc δ (S.hi 1-δ)) :
    Valid A γ η z (across S q) B (far S η z) L 1 := by
  refine ⟨by unfold across;fun_prop,M.far,?_⟩
  intro t ht hcut y hy
  have hu : 0<t-γ*η := by
    have hh := (scaled hg hcut M.height).2
    rw [one_mul] at hh
    linarith only [hh,mul_lt_of_lt_one_left ht H.unit]
  have h₀ : -(γ*far S η z/(1*t)) ≤ y ↔ γ*z 0 + (1*t)*(S.width-y) ≤ S.width*(t-γ*η) := by
    rw [one_mul,← neg_div,div_le_iff₀ ht,far]
    constructor <;> intro HH <;> linarith only [HH]
  rw [h₀]
  constructor
  · intro hh
    exact (model_strip h hh).2
  intro hx
  apply chord_model h hg.le hu
  · refine ⟨?_,hx⟩
    change 0 ≤ γ*z 0 + (1*t)*(S.width-y)
    linarith only [(scaled hg hcut M.near).1,
      mul_le_mul_of_nonneg_left (show L≤S.width-y by linarith only [H.width,hy.2]) ht.le]
  change γ*z 1 + (1*t)*q ∈ Icc 0 (S.hi 0*(t-γ*η)+rise S*(γ*z 0+(1*t)*(S.width-y)))
  have hv := vertical_margin H hy
  constructor
  · linarith only [(scaled hg hcut M.lower).1,mul_le_mul_of_nonneg_left (hv.2.trans hq.1) ht.le]
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp hv.1).2 ht.le
  have he : rise S*S.width=S.hi 1-S.hi 0 := div_mul_cancel₀ _ S.pos.ne'
  linarith only [hh,(scaled hg hcut M.upper).2,mul_le_mul_of_nonneg_left hq.2 ht.le,
    congrArg (t*·) he]

end Planar.XR
