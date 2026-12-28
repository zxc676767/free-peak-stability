import LHMixed

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P : Set (Space 2)} {a b c p x y z t s u v : ℝ}

theorem mono (hA : Body A) (hB : Body B) (hP : Body P) (h : A⊆B) :
    mixed A P ≤ mixed B P := by
  by_contra! he
  let t := (volume.real B+1)/(2*(mixed A P-mixed B P))
  have hd : 0<2*(mixed A P-mixed B P) := mul_pos (by norm_num) (sub_pos.mpr he)
  have ht : 0≤t := div_nonneg (add_nonneg measureReal_nonneg zero_le_one) hd.le
  have hsub : A+t • P ⊆ B+t • P := by
    rintro _ ⟨a,ha,p,hp,rfl⟩
    exact Set.add_mem_add (h ha) hp
  have hv := measureReal_mono (μ:=volume) hsub (hB.add (hP.smul t)).compact.measure_lt_top.ne
  rw [increment hA hP ht,increment hB hP ht] at hv
  have hx : t*(2*(mixed A P-mixed B P))=volume.real B+1 := div_mul_cancel₀ _ hd.ne'
  linarith only [hx,hv,measureReal_nonneg (μ:=volume) (s:=A)]

/-- P is a summand of R times a body up to translation, expressed by mixed areas. -/
def Summand (B P : Set (Space 2)) (R : ℝ) :=
  ∃ C, Body C ∧ ∀ A, PR.Solid A → mixed A P+mixed A C=R*mixed A B

theorem summand_of_eq {R : ℝ} (hB : Body B) (hP : Body P) (hC : Body C)
    (hR : 0≤R) (h : P+C=R • B) : Summand B P R := by
  refine ⟨C,hC,fun A hA => ?_⟩
  rw [symm A P,symm A C,← add hP hC (body hA),h,smul hB (body hA) hR,symm A B]

theorem Summand.bound {R : ℝ} (h : Summand B P R) (hA : PR.Solid A) :
    mixed A P ≤ R*mixed A B := by
  obtain ⟨C,hC,hm⟩ := h
  rw [← hm _ hA]
  exact le_add_of_nonneg_right (mixed_nn (body hA) hC)

end Planar.LH
