import IIRTrial
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IK
open Dimension ND NP NJ OP OQ BL HG QA KY IAC
variable {n : ℕ} {C U K : Set (Space n)} {p : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F A B G : Dir n → ℝ} {ω : Dir n} {D E : Dual n → ℝ}

variable {J : ℕ → Set (Space n)} {r s c k : ℝ} {a : ℕ → ℝ}

def offset (r : ℝ) := -(1+r)/(1-r)

theorem point {L R : Set (Space n)} (hl : PR.Solid L) (hr : PR.Solid R)
    (h : C=OP.mid L R) (hw : Touch C ω.1 (nu C 0 ω)) (hd : 0<δ)
    (ha : r∈Ioo (0:ℝ) 1) (hx : ∀ x∈R, r • x + (1-r) • p ∈ L) :
    (nu C 0 ω p-1)/δ ≤ offset r*((supVal R (nu C 0 ω)-supVal L (nu C 0 ω))/(2*δ)) := by
  let l := nu C 0 ω
  have he : supVal C l=1 := hw.support
  rw [h,OP.mid,OR.mid_segment,OQ.support hl hr (by constructor <;> norm_num)] at he
  obtain ⟨x,hx',he',_⟩ := sup_bound hr l
  have hv := sup_mem hl (hx x hx') l
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,←he'] at hv
  change (l p-1)/δ ≤ offset r*((supVal R l-supVal L l)/(2*δ))
  have hu := sub_pos.mpr ha.2
  rw [offset,div_mul_div_comm,div_le_div_iff₀ hd (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hv hd.le,
    congrArg (fun y => (1-r)*δ*y) he]

end Planar.IK