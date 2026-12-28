import DimensionAnalytic

/-! Exact normalization of the height moment in dimension n. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Dimension
variable {n : ℕ} {s t : ℝ} {f : Space n → ℝ}
variable {α q : ℝ}

def Cn (n : ℕ) (p : ℝ) := (∏ j ∈ Finset.Icc 1 n, (p+(j:ℝ))) / (n.factorial:ℝ)
def Pn (n : ℕ) (ν : Measure ℝ) (q : ℝ) := Cn n (q-1) * ∫ x, x^(q-1) ∂ν
def qIndex (s α : ℝ) := 1+(1-α)/s
def prefactor (s : ℝ) (f : Space n → ℝ) := s^n * (n.factorial:ℝ) * area (positive f)

theorem qIndex_positive (hs : 0 < s) : 0 < qIndex s α ↔ α < 1+s := by
  rw [qIndex,show (0 < 1+(1-α)/s) ↔ -1 < (1-α)/s by constructor <;> intro h <;> linarith,
    lt_div_iff₀ hs]
  constructor <;> intro h <;> linarith

theorem qIndex_affine (s x y : ℝ) {a b : ℝ} (e : a+b=1) :
    qIndex s (a*x+b*y) = a*qIndex s x + b*qIndex s y := by
  unfold qIndex
  rw [show b = 1-a by linarith]
  ring

theorem Density.prefactor_pos (h : Density s f) (hs : 0 < s) :
    0 < prefactor s f :=
  mul_pos (mul_pos (pow_pos hs n) (Nat.cast_pos.mpr (Nat.factorial_pos _))) (h.area_pos hs)

theorem factor_product (hs : 0 < s) (n : ℕ) (α : ℝ) :
    (∏ j ∈ Finset.Icc 1 n, (1-α+(j:ℝ)*s)) =
      s^n * (∏ j ∈ Finset.Icc 1 n, ((1-α)/s+(j:ℝ))) := by
  have he (j : ℕ) : 1-α+(j:ℝ)*s = s*((1-α)/s+(j:ℝ)) := by
    rw [mul_add,mul_div_cancel₀ _ hs.ne',mul_comm s]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Nat.card_Icc,Nat.add_sub_cancel]

theorem Density.L_normalized (h : Density s f) (hs : 0 < s) (α : ℝ) :
    L n s f α = prefactor s f * (M f)^(1-α) * Pn n (law s f) (qIndex s α) := by
  rw [h.L_eq hs,factor_product hs,Pn,qIndex,add_sub_cancel_left,Cn,prefactor]
  have hp : (n.factorial:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have he (u v w x y : ℝ) : u*v*(w*(x*y)) = u*(n.factorial:ℝ)*x*w*(v/(n.factorial:ℝ)*y) := by
    field_simp
    ring
  exact he _ _ _ _ _

theorem Density.Pn_pos (h : Density s f) (hs : 0 < s) (hq : 0 < q) :
    0 < Pn n (law s f) q := by
  let α := 1-s*(q-1)
  have he : qIndex s α = q := by
    rw [qIndex,show 1-α = s*(q-1) by unfold α; ring,mul_div_cancel_left₀ _ hs.ne']
    ring
  have hp := h.L_pos hs ((qIndex_positive hs).mp (by rwa [he]))
  rw [h.L_normalized hs,he] at hp
  exact pos_of_mul_pos_right hp
    (mul_pos (h.prefactor_pos hs) (Real.rpow_pos_of_pos (h.M_eq hs).1 _)).le

theorem Density.logL_normalized (h : Density s f) (hs : 0 < s) (ha : α < 1+s) :
    Real.log (L n s f α) =
      Real.log (prefactor s f) + (1-α)*Real.log (M f) +
        Real.log (Pn n (law s f) (qIndex s α)) := by
  have hp := h.prefactor_pos hs
  have hm := Real.rpow_pos_of_pos (h.M_eq hs).1 (1-α)
  rw [h.L_normalized hs,Real.log_mul (mul_pos hp hm).ne'
    (h.Pn_pos hs ((qIndex_positive hs).mpr ha)).ne',Real.log_mul hp.ne' hm.ne',
    Real.log_rpow (h.M_eq hs).1]

theorem Pn_plane (ν : Measure ℝ) : Pn 2 ν = Planar.P ν := by
  ext q
  unfold Pn P
  congr 1
  norm_num [Cn,Nat.factorial,show Finset.Icc (1:ℕ) 2 = {1,2} by decide]
  ring

end Planar.Dimension