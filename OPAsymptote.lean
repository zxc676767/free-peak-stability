import OPWindow
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension JS JGTV ND Ref
variable {n m : ℕ} {s u v y a t c E : ℝ}
  {f : Space n → ℝ}

variable {x b d : ℝ} {U F G : ℕ → ℝ}


def Lower (F : ℕ → ℝ) (a : ℝ) := ∀ c<a, ∀ᶠ j in atTop, c<F j

theorem Lower.scale (h : Lower F a) (hu : Tendsto U atTop (𝓝 b)) (hb : 0<b) :
    Lower (fun j => U j*F j) (b*a) := by
  intro d hd
  obtain ⟨r,hr,hr'⟩ := exists_between ((div_lt_iff₀' hb).mpr hd)
  filter_upwards [hu.eventually_const_lt hb,h r hr',
    (hu.mul_const r).eventually_const_lt ((div_lt_iff₀' hb).mp hr)] with j hj hj' hj''
  exact hj''.trans (mul_lt_mul_of_pos_left hj' hj)

theorem Lower.raise (h : Lower F a) (hu : ∀ᶠ j in atTop, F j≤G j) : Lower G a := by
  intro c hc
  filter_upwards [h c hc,hu] with j hj hj'
  exact hj.trans_le hj'

theorem Lower.unscale (h : Lower (fun j => U j*F j) (b*a))
    (hu : Tendsto U atTop (𝓝 b)) (hb : 0<b) : Lower F a := by
  have he := h.scale (hu.inv₀ hb.ne') (inv_pos.mpr hb)
  rw [inv_mul_cancel_left₀ hb.ne'] at he
  refine he.raise ?_
  filter_upwards [hu.eventually_const_lt hb] with j hj
  rw [inv_mul_cancel_left₀ hj.ne']

def divided : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, x, y => x^n + y*divided n x y

theorem divided_eq (n : ℕ) (x y : ℝ) :
    x^n-y^n=(x-y)*divided n x y := by
  induction n with
  | zero => simp [divided]
  | succ n ih =>
    rw [pow_succ,pow_succ,divided]
    linear_combination y*ih

theorem divided_diag (n : ℕ) (x : ℝ) : divided n x x=(n:ℝ)*x^(n-1) := by
  induction n with
  | zero => simp [divided]
  | succ n ih =>
    rcases n.eq_zero_or_pos with h|h
    · subst n;simp [divided]
    rw [divided,ih,←mul_assoc,mul_comm x (n:ℝ),mul_assoc,←pow_succ',Nat.sub_add_cancel h]
    push_cast
    ring

theorem divided_cont (n : ℕ) : Continuous (fun p : ℝ × ℝ => divided n p.1 p.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [divided]
    exact (continuous_fst.pow _).add (continuous_snd.mul ih)

end Planar.OP
