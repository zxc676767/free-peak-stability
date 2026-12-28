import XTCross

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.XT
open Ref
variable {n : ℕ} {s t m B y z : ℝ} {e : ℕ → ℝ → ℝ}

def optimum (n : ℕ) (s B y : ℝ) := B*loss n s (median n s) y

theorem opt_int (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (B : ℝ) :
    IntegrableOn (optimum n s B) (Ioi 0) := (loss_int hn hs _).const_mul B

theorem opt_mass (n : ℕ) (s B : ℝ) :
    (∫ y in Ioi 0, optimum n s B y) = B*spread n s := by
  rw [spread,←integral_const_mul]
  rfl

theorem opt_nonneg (n : ℕ) (s : ℝ) (hB : 0≤B) (hy : 0<y) : 0≤optimum n s B y :=
  mul_nonneg hB (mul_nonneg (w_pos n s hy).le (abs_nonneg _))

theorem opt_eq (n : ℕ) (s B : ℝ) (hy : 0<y) :
    optimum n s B y/w n s y = B*|(T s y)⁻¹ - median n s| := by
  rw [optimum,loss,div_eq_iff (w_pos n s hy).ne']
  ring

/-- Attaining losses for the scalar two-point problem. -/
theorem opt_feasible (n : ℕ) (s : ℝ) (hB : 0≤B) (hy : 0<y) (hz : 0<z) :
    B*((T s y)⁻¹-(T s z)⁻¹) ≤ optimum n s B y/w n s y+optimum n s B z/w n s z := by
  rw [opt_eq _ _ _ hy,opt_eq _ _ _ hz,←mul_add]
  apply mul_le_mul_of_nonneg_left _ hB
  linarith only [le_abs_self ((T s y)⁻¹-median n s),neg_le_abs ((T s z)⁻¹-median n s)]

theorem opt_cross (hs : 0<1+(n:ℝ)*s) (B : ℝ) (hy : y∈Ioc 0 (cut n s))
    (hz : z∈Ioi (cut n s)) :
    optimum n s B y/w n s y+optimum n s B z/w n s z = B*((T s y)⁻¹-(T s z)⁻¹) := by
  have ht := (cut_spec hs).1
  have hl : median n s ≤ (T s y)⁻¹ :=
    (inv_le_inv₀ (T_pos s ht) (T_pos s hy.1)).mpr ((T_strict s).monotone hy.2)
  have hr : (T s z)⁻¹ ≤ median n s :=
    (inv_le_inv₀ (T_pos s (ht.trans hz)) (T_pos s ht)).mpr ((T_strict s).monotone hz.le)
  rw [opt_eq _ _ _ hy.1,opt_eq _ _ _ (ht.trans hz),
    abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonpos (sub_nonpos.mpr hr)]
  ring

/-- Lossless median pairing for pointwise asymptotic two-height estimates. -/
theorem sharp (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hi : ∀ᶠ j in atTop, IntegrableOn (e j) (Ioi 0))
    (hp : ∀ᶠ j in atTop, ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0≤e j y)
    (h : ∀ y z : ℝ, 0<y → y<z → ∀ r : ℝ, r<B*((T s y)⁻¹-(T s z)⁻¹) →
      ∀ᶠ j in atTop, r≤e j y/(Real.exp (-y)*T s y^n)+e j z/(Real.exp (-z)*T s z^n)) :
    ∀ r : ℝ, r<B*spread n s → ∀ᶠ j in atTop, r≤∫ y in Ioi 0, e j y := by
  obtain ⟨ht,hl,hr⟩ := cut_spec hs
  rw [←opt_mass]
  refine cross ht (half_pos (FG.J_pos hs)) (w_int hs) (fun _ hy => w_pos n s hy) hl hr
    hi hp (opt_int hn hs B) ?_
  intro y hy z hz r h₀
  rw [opt_cross hs B hy hz] at h₀
  exact h y z hy.1 (hy.2.trans_lt hz) r h₀

end Planar.XT
