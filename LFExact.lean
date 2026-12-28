import LFWindow
import LBHelpers

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB.Patch
open Dimension ND Ref BP BL PR
variable {s c u t γ η L r B D d β H ρ α δ v : ℝ} {F : Set E} {p : ℝ → E}
  {z x : E} {i : Face}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

def input (u γ η : ℝ) (z : E) (p : ℝ → E) (L r t : ℝ) : Set ℝ :=
  Icc (-L) L ∩ {h | γ • z + (r*t) • p h ∈ model u γ η t}

theorem exact_window (S : Strip u i p L ρ) (M : Bounded u B η z)
    (hg : 0 < γ) (hr : r ∈ Ioc (0:ℝ) 1) (ht : 0 < t)
    (he0 : r * base i = base i) (hc : B*γ ≤ ρ*(r*t)) :
    input u γ η z p L r t =
      Icc (-(γ*rate u i η z/(r*t))) L ∧
    volume.real (input u γ η z p L r t) = L+γ*rate u i η z/(r*t) := by
  have hv := hr.2
  have h0 := mul_pos hr.1 ht
  have hm := hc
  have ht' : 0 ≤ t-γ*η := by
    have h := hm.trans ((mul_le_of_le_one_left h0.le S.small).trans
      (mul_le_of_le_one_left ht.le hv))
    linarith only [h,mul_le_mul_of_nonneg_right ((le_abs_self _).trans M.param) hg.le]
  have hd : |γ*rate u i η z/(r*t)| ≤ L := by
    rw [abs_div,abs_of_pos h0,abs_mul,abs_of_pos hg,div_le_iff₀ h0]
    calc
      _ ≤ B*γ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (M.rates i) hg.le
      _ ≤ _ := hm.trans (mul_le_mul_of_nonneg_right S.side h0.le)
  let v := γ*rate u i η z/(r*t)
  have he : input u γ η z p L r t = Icc (-v) L := by
    ext h
    simp only [input,mem_inter_iff,mem_setOf_eq,model_iff]
    have had : h ∈ Icc (-L) L → (r*t*outer u i (p h) ≤ t*base i+γ*rate u i η z ↔ -v ≤ h) := by
      intro hh
      have hb : r*t*base i = t*base i := by
        rw [mul_comm r, mul_assoc t]; exact congrArg (t*·) he0
      rw [S.graph h hh,mul_sub,hb,show -v = -(γ*rate u i η z)/(r*t) by rw [neg_div]]
      rw [div_le_iff₀ h0]
      constructor <;> intro hj <;> linarith only [hj]
    constructor
    · rintro ⟨hh,_,ha⟩
      exact ⟨(had hh).mp (ha i),hh.2⟩
    intro hh
    have hh' : h ∈ Icc (-L) L := ⟨(neg_le_neg (abs_le.mp hd).2).trans hh.1,hh.2⟩
    refine ⟨hh',ht',fun j => ?_⟩
    by_cases he' : j = i
    · subst j
      exact (had hh').mpr hh.1
    have h1 := mul_le_mul_of_nonneg_left (S.margin h hh' j he') h0.le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht.le hv)
      (base_nonneg j)
    have h3 := mul_le_mul_of_nonneg_right (abs_le.mp (M.rates j)).1 hg.le
    change r*t*outer u j (p h) ≤ _
    change r*t*base j ≤ _ at h2
    linarith only [h1,h2,h3,hm]
  refine ⟨he,?_⟩
  rw [he,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr (show -v ≤ L by
    exact (neg_le_abs _).trans hd)),sub_neg_eq_add]
end Planar.LB.Patch
