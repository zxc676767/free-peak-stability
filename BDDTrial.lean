import BDDBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDD
open Dimension ND Ref
variable {n : ℕ} {s a B V C d β r δ y : ℝ} {K : Set (Space n)} {z : Space n}
  {f : Space n → ℝ} {G : ℕ → Space n → ℝ} {W : ℕ → Set (Space n)}
  {p : ℕ → Space n} {D : ℕ → ℝ} {P Q : ℝ → ℝ}

theorem radius (s y δ : ℝ) :
    0<T s y+T (-s) δ ↔ -δ<y := by
  have h : 0<T s (δ+y) ↔ -δ<y := by
    rw [←T_zero s,(T_strict s).lt_iff_lt]
    constructor <;> intro h <;> linarith only [h]
  rw [LB.shift_add,add_comm (T (-s) δ),mul_pos_iff_of_pos_left (Real.exp_pos _)] at h
  exact h

/-- The unnormalized comparison has peak M f exp δ. The overlap is
represented by the truncated shell away from the unique peak height. -/
theorem trial (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (hk : PR.Solid K) (h₀ : 0∈K) (z : Space n) (δ : ℝ) :
    ∃ (c : ℝ) (g : Space n → ℝ), 0<c ∧ Law s g ∧ BL.mean g = Center.mu n s ∧
      M g=c*M f*Real.exp δ ∧
      ∀ y, y≠ -δ → HI.slice (c⁻¹ • g) (M f) y=shell K z (T s y+T (-s) δ) := by
  obtain ⟨c,g,hc,hg,hm,hM,hp,hz⟩ := BBD.trial hn hs hf hk h₀ z δ
  refine ⟨c,g,hc,hg,hm,hM,?_⟩
  intro y hy
  rcases lt_or_gt_of_ne hy with h|h
  · rw [hz y h,shell_nonpos _ _ (not_lt.mp ((radius _ _ _).not.mpr (not_lt.mpr h.le)))]
  rw [hp y h,shell_pos _ _ ((radius _ _ _).mpr h)]

theorem overhang (hk : PR.Solid K) (hy : y∈Ioo (-r) 0) (z : Space n) :
    Real.exp (-y)*volume.real (shell K z (T s y+T (-s) δ)) ≤
      Real.exp r*max (T (-s) δ) 0^n*volume.real K := by
  have hh := hk.pos
  have hn : 0≤max (T (-s) δ) 0 := le_max_right _ _
  by_cases hx : 0<T s y+T (-s) δ
  · have hu : T s y+T (-s) δ ≤ max (T (-s) δ) 0 :=
      (add_le_of_nonpos_left ((T_strict s).monotone hy.2.le |>.trans_eq (T_zero s))).trans
        (le_max_left _ _)
    rw [shell_pos _ _ hx,BL.shell_vol _ _ hx.le,mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hy.1]))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hu n) hh.le)
      (mul_nonneg (pow_pos hx n).le hh.le) (Real.exp_pos _).le
  rw [shell_nonpos _ _ (not_lt.mp hx),measureReal_empty,mul_zero]
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hn _)) hh.le

end Planar.BDD
