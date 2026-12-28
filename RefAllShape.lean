import RefAllCone

/-! Pointwise concavity, including the logarithmic case and the convex
negative-power case, on the full positive set of the radial law. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Ref
open Dimension

variable {n : ℕ} {s d : ℝ} {x y : Space n} {a b : ℝ}

theorem norm_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : Space n) :
    ‖a • x + b • y‖ ≤ a*‖x‖+b*‖y‖ := by
  apply (norm_add_le _ _).trans
  simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]

theorem cone_domain (n : ℕ) (s : ℝ) (hd : 0 < d) :
    Convex ℝ (positive (@cone s d n)) := by
  intro x hx y hy a b ha hb he
  apply (cone_pos hd).mpr
  rcases le_total 0 s with hs|hs
  · have hx' := (cone_pos hd).mp hx
    have hy' := (cone_pos hd).mp hy
    have hpos : 0 < a*(1-s*‖x‖)+b*(1-s*‖y‖) := by
      rcases ha.eq_or_lt with h|h
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx'.le) (mul_pos (by linarith) hy')
      · exact add_pos_of_pos_of_nonneg (mul_pos h hx') (mul_nonneg hb hy'.le)
    linarith only [hpos,he,mul_le_mul_of_nonneg_left (norm_bound ha hb x y) hs]
  exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hs (norm_nonneg _)).trans_lt one_pos)

theorem cone_pow (hd : 0 < d) (hs : s ≠ 0) (hx : x ∈ positive (cone s d)) :
    (cone s d x)^s = d^s * (1-s*‖x‖) := by
  have hp := (cone_pos hd).mp hx
  rw [cone,if_neg hs,max_eq_left hp.le, Real.mul_rpow hd.le (Real.rpow_nonneg hp.le _),
    one_div,Real.rpow_inv_rpow hp.le hs]

theorem cone_positive (n : ℕ) (hd : 0 < d) (hs : 0 < s) :
    ConcaveOn ℝ (positive (@cone s d n)) (fun x => (cone s d x)^s) := by
  refine ⟨cone_domain _ _ hd,?_⟩
  intro x hx y hy a b ha hb he
  simp only [smul_eq_mul]
  rw [cone_pow hd hs.ne' hx, cone_pow hd hs.ne' hy,
    cone_pow hd hs.ne' (cone_domain n s hd hx hy ha hb he)]
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_bound ha hb x y) hs.le) (Real.rpow_nonneg hd.le s)
  linarith only [hh,congrArg (fun t => t*d^s) he]

theorem cone_log (n : ℕ) (hd : 0 < d) :
    ConcaveOn ℝ (positive (@cone 0 d n)) (fun x => Real.log (cone 0 d x)) := by
  refine ⟨cone_domain _ _ hd,?_⟩
  intro x _ y _ a b ha hb he
  simp only [smul_eq_mul,cone,↓reduceIte,Real.log_mul hd.ne' (Real.exp_pos _).ne',Real.log_exp]
  linarith only [norm_bound ha hb x y,congrArg (fun t => t*Real.log d) he]

theorem cone_negative (n : ℕ) (hd : 0 < d) (hs : s < 0) :
    ConvexOn ℝ (positive (@cone s d n)) (fun x => (cone s d x)^s) := by
  refine ⟨cone_domain _ _ hd,?_⟩
  intro x hx y hy a b ha hb he
  simp only [smul_eq_mul]
  rw [cone_pow hd hs.ne hx, cone_pow hd hs.ne hy,
    cone_pow hd hs.ne (cone_domain n s hd hx hy ha hb he)]
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonpos_left (norm_bound ha hb x y) hs.le) (Real.rpow_nonneg hd.le s)
  linarith only [hh,congrArg (fun t => t*d^s) he]

end Planar.Ref
