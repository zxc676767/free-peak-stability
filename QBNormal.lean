import QBRatio
import QBLimit

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.QB
variable {β : ℝ} {r k j t : ℕ}


def L (r : ℕ) (β : ℝ) (j : ℕ) := Real.sqrt (β * B r (j+1))
def e (r : ℕ) (β : ℝ) (j : ℕ) := E r β (N j) (N j)
def c (r : ℕ) (β : ℝ) (j : ℕ) := (N j:ℝ)/D r β (N j)
def u (r : ℕ) (β : ℝ) := Real.sqrt (1-1/(72*r*β))
def v (r : ℕ) (β : ℝ) := 1/(2*Real.sqrt (r*β))

theorem Rate.r_pos (h : Rate r β) : 0 < r := lt_trans (by decide) h.r_large

theorem Rate.B_pos (h : Rate r β) (j : ℕ) : 0 < B r (j+1) := by
  rw [B_succ]
  exact Nat.add_pos_right _ (Nat.mul_pos h.r_pos (N_pos j))

theorem Rate.L_pos (h : Rate r β) (j : ℕ) : 0 < L r β j :=
  Real.sqrt_pos.mpr (mul_pos h.pos (by exact_mod_cast h.B_pos j))

theorem Rate.L_sq (h : Rate r β) (j : ℕ) : L r β j ^ 2 = β * B r (j+1) :=
  Real.sq_sqrt (mul_nonneg h.pos.le (Nat.cast_nonneg _))

theorem Rate.B_limit (h : Rate r β) :
    Tendsto (fun j => (β * B r j)/(L r β j)^2) atTop (𝓝 0) := by
  apply (B_small h.r_pos).congr'
  filter_upwards with j
  rw [h.L_sq,mul_div_mul_left _ _ h.pos.ne']

theorem Rate.e_top (h : Rate r β) : Tendsto (e r β) atTop atTop := by
  have hn := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp N_tendsto
  have hp : 0 < (r:ℝ)*β-1/72 := by linarith [h.lower]
  rw [← tendsto_natCast_atTop_iff (R:=ℝ)]
  apply ((h.e_limit.comp N_tendsto).pos_mul_atTop hp hn).congr'
  filter_upwards with j
  exact div_mul_cancel₀ _ (by exact_mod_cast (N_pos j).ne' : (N j:ℝ) ≠ 0)

theorem Rate.L_top (h : Rate r β) : Tendsto (L r β) atTop atTop := by
  have ht : Tendsto (fun j => B r (j+1)) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr (B_tendsto h.r_pos)
  have hn := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht).const_mul_atTop h.pos
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hn.eventually (eventually_ge_atTop (b^2))] with j hj
  exact (le_abs_self b).trans ((Real.sqrt_sq_eq_abs b) ▸ Real.sqrt_le_sqrt hj)

theorem Rate.u_mem (h : Rate r β) : u r β ∈ Ioo 0 1 := by
  have hr := h.r_pos
  have hp := h.pos
  have hx : 0 < 1/(72*r*β) := by positivity
  have hy : 1/(72*r*β) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [h.lower]
  refine ⟨Real.sqrt_pos.mpr (sub_pos.mpr hy),?_⟩
  rw [u,Real.sqrt_lt' (by norm_num)]
  linarith

theorem Rate.v_pos (h : Rate r β) : 0 < v r β := by
  have hpos := h.pos
  have hr := h.r_pos
  unfold v;positivity

end Planar.QB
