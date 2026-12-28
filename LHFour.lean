import LHForm

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P : Set (Space 2)} {a b c p x y z t s u v : ℝ}

theorem four_raw (hA : PR.Solid A) (hB : PR.Solid B) (hC : PR.Solid C)
    (hP : Body P) :
    (Q B A P-Q B C P)^2 ≤
      (Q B A A-2*Q B A C+Q B C C)*((mixed P B)^2-volume.real B*volume.real P) := by
  have hp := mixed_sq hP (body hB)
  rw [mul_comm (volume.real P)] at hp
  rcases lt_trichotomy (Q B A P) (Q B C P) with h|h|h
  · exact one_side (projected hA hB hC) hp (sub_neg.mpr h) fun _ ht => move hA hB hC hP ht
  · rw [h,sub_self,zero_pow (by decide : 2≠0)]
    exact mul_nonneg (projected hA hB hC) hp
  have he := one_side (projected hC hB hA) hp (sub_neg.mpr h)
    (fun _ ht => move hC hB hA hP ht)
  simp only [Q,symm C A] at he ⊢
  linarith only [he]

/-- Cauchy–Schwarz for finite differences of convex bodies after projection
orthogonal to the unit-area body B. P can have zero area. -/
theorem four (hA : PR.Solid A) (hB : PR.Solid B) (hC : PR.Solid C) (hP : Body P)
    (hb : volume.real B=1) :
    (mixed A P-mixed C P-(mixed A B-mixed C B)*mixed B P)^2 ≤
      (LA.defect A C+(mixed A B-mixed C B)^2)*((mixed B P)^2-volume.real P) := by
  have h := four_raw hA hB hC hP
  simp only [Q,diag hA,diag hC,hb,symm P B] at h
  rw [LA.defect]
  linarith only [h]

theorem four_scaled (hA : PR.Solid A) (hB : PR.Solid B) (hC : PR.Solid C) (hP : Body P)
    (hb : volume.real B=1) (t : ℝ) {d : ℝ} (hd : 0≤d)
    (he : t^2*LA.defect A C ≤ d^2) :
    |t*(mixed A P-mixed C P)-t*(mixed A B-mixed C B)*mixed B P| ≤
      (d+|t*(mixed A B-mixed C B)|)*Real.sqrt ((mixed B P)^2-volume.real P) := by
  have hp := mixed_sq (body hB) hP
  rw [hb,one_mul] at hp
  let l := t*(mixed A B-mixed C B)
  have hu : t^2*(LA.defect A C+(mixed A B-mixed C B)^2) ≤ (d+|l|)^2 := by
    rw [mul_add,← mul_pow,← show l=t*(mixed A B-mixed C B) from rfl]
    nlinarith only [he,mul_nonneg hd (abs_nonneg l),sq_abs l]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hp)
  linarith only [mul_le_mul_of_nonneg_left (four hA hB hC hP hb) (sq_nonneg t)]

end Planar.LH
