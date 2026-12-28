import JGTVSecant

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


open scoped Pointwise
open JGTV
variable {A B : Set (Space n)}


open BL

theorem shift (s u v y : ℝ) (f : Space n → ℝ) (z : Space n)
    (hd : 0<scale s u v f*(T s y+offsetF s u v f)) :
    H s u v f z y = shell (H s u v f 0 y)
      ((scale s u v f*(T s y+offsetF s u v f))⁻¹ • (-z)) 1 := by
  ext x
  rw [shell_iff one_pos,inv_one,one_smul,H,H,HG.body,HG.body,mem_setOf_eq,mem_setOf_eq,
    zero_add,smul_sub,smul_inv_smul₀ hd.ne',sub_neg_eq_add,add_comm]

theorem shell_double (A : Set (Space n)) (z w : Space n) :
    shell (shell A z 1) w 1=shell A (w+z) 1 := by
  simp only [shell,image_image,one_smul,add_assoc]

theorem relative_translation (hf : Law s f) (hu : 0<u) (hv : u<v) (hk : 0<slopeF s u v f)
    (hc : 0≤offsetF s u v f) (w : Space n) :
    ∃ z, discrepancy s u v f z =
      HG.delta (shell (H s u v f 0 u) w 1) (H s u v f 0 v) := by
  let A := scale s u v f*(T s u+offsetF s u v f)
  let B := scale s u v f*(T s v+offsetF s u v f)
  have ha : 0<A := mul_pos (scale_pos hf hk) (add_pos_of_pos_of_nonneg (T_pos _ hu) hc)
  have hab : A<B := mul_lt_mul_of_pos_left (add_lt_add_right (T_strict s hv) _) (scale_pos hf hk)
  have hb := ha.trans hab
  have hn : A⁻¹-B⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_inv₀ hb ha |>.mpr hab).ne'
  let z := -((A⁻¹-B⁻¹)⁻¹ • w)
  have hw : -(B⁻¹ • (-z)) + A⁻¹ • (-z) = w := by
    rw [add_comm,← sub_eq_add_neg,← sub_smul,show -z=(A⁻¹-B⁻¹)⁻¹ • w from neg_neg _,
      smul_inv_smul₀ hn]
  refine ⟨z,?_⟩
  have he := HG.delta_shell (H s u v f z u) (H s u v f z v) (-(B⁻¹ • (-z))) one_pos
  rw [one_pow,one_mul,shift s u v u f z ha,shift s u v v f z hb,
    shell_double,shell_double,hw,neg_add_cancel] at he
  simp only [show ∀ U : Set (Space n), shell U 0 1 = U from fun U => by simp [shell]] at he
  rw [discrepancy,shift s u v u f z ha,shift s u v v f z hb]
  exact he.symm

end Planar.JS
