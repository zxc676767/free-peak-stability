import LHFrame
import LHHeight

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}
namespace Frame
open KG
variable {w : ℝ} {S : Set E} {p : E}

def tilt (Q : KG.Profile S) := Q.hi 1 - Q.hi 0

theorem slab (Q : KG.Profile S) (hv : volume.real S=1) (hp : p∈S) :
    |(normalize Q.width (tilt Q) p).2-(Q.width*Q.hi 0-tilt Q*Q.left)| ≤ 4 := by
  let x := (p.1-Q.left)/Q.width
  have hs := Q.support p hp
  have hx : x ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hs.1) Q.pos.le,
      (div_le_one Q.pos).mpr (by linarith only [hs.2])⟩
  have he : Q.width*x=p.1-Q.left := mul_div_cancel₀ _ Q.pos.ne'
  have hy := (Q.slice x hx p.2).mp (by rw [he,add_sub_cancel];exact hp)
  have h₁ : (1-x)*Q.hi 0 + x*Q.hi 1 ≤ Q.hi x := by
    simpa using Q.concaveHi.2 (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) (sub_nonneg.mpr hx.2) hx.1 (by ring)
  have h₂ : (1-x)*Q.lo 0 + x*Q.lo 1 ≤ Q.lo x := by
    simpa using Q.concaveLo.2 (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) (sub_nonneg.mpr hx.2) hx.1 (by ring)
  have h₃ : -Q.lo x ≤ (1-x)*Q.hi 0 + x*Q.hi 1 := by
    linarith only [h₂,mul_le_mul_of_nonneg_left (Q.edge 0 (left_mem_Icc.mpr zero_le_one))
      (sub_nonneg.mpr hx.2),mul_le_mul_of_nonneg_left
      (Q.edge 1 (right_mem_Icc.mpr zero_le_one)) hx.1]
  rw [normalize,abs_le]
  simp only [tilt]
  have hw := cap Q hv hx
  constructor
  · linarith only [hw,mul_le_mul_of_nonneg_left h₁ Q.pos.le,
      mul_le_mul_of_nonneg_left hy.1 Q.pos.le,congrArg (fun z => z*(Q.hi 1-Q.hi 0)) he]
  linarith only [hw,mul_le_mul_of_nonneg_left h₃ Q.pos.le,
    mul_le_mul_of_nonneg_left hy.2 Q.pos.le,congrArg (fun z => z*(Q.hi 1-Q.hi 0)) he]

theorem frame (Q : KG.Profile S) (hv : volume.real S=1) (h₀ : 0∈S) :
    ∃ m : E ≃L[ℝ] E, MeasurePreserving m volume volume ∧
    ∀ p∈S, ‖m p‖ ≤ 8 := by
  refine ⟨map Q.pos (tilt Q),normalize_preserving Q.pos _,fun p hp => ?_⟩
  have h₁ := Q.support p hp
  have h₂ := Q.support 0 h₀
  change (0:ℝ)∈Icc _ _ at h₂
  change ‖normalize Q.width (tilt Q) p‖ ≤ 8
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  constructor
  · change |p.1/Q.width|≤8
    rw [abs_div,abs_of_pos Q.pos,div_le_iff₀ Q.pos,abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,Q.pos]
  have h := slab Q hv h₀
  simp [normalize] at h
  have h' := slab Q hv hp
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp h').1,(abs_le.mp h').2]

end Frame

end Planar.LH
