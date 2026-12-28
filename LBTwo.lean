import LBGood

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

open scoped Pointwise
open HG
variable {x : E} {C A U R p : ℝ} {K L : Set E}

theorem two_levels (hs : 0<1+2*s) (hu : 0<u) (hc : 0≤c) (hc' : c≤1)
    (hD : budget s u C*c < Vmin u s) (hg : Law s g) (he : tv (lawFn s u c) g ≤ C*c)
    (hK : PR.Solid K) (h₀ : 0∈K) (hG : g = TD.gauge s (M g) K z) :
    ∃ A B, Two s u (T (-s) (shift (lawFn s u c) g)) (Real.exp (-s*shift (lawFn s u c) g))
      (budget s u C*c) K z A B := by
  let τ := shift (lawFn s u c) g
  obtain ⟨hf,_,_⟩ := normalized hs hu hc
  obtain ⟨y,hy,hr,hU⟩ := good hs hu hc hc' hg he le_rfl (by norm_num)
  obtain ⟨v,hv,_,hV⟩ := good hs hu hc hc' hg he (by norm_num) (le_refl 3)
  norm_num at hy hv
  have hmf := hf.M_eq.1
  have hmg := hg.M_eq.1
  have hshift (t : ℝ) : M (lawFn s u c) * Real.exp (-t) = M g * Real.exp (-(τ+t)) := by
    rw [neg_add,Real.exp_add,← mul_assoc]
    have hx : M g * Real.exp (-τ) = M (lawFn s u c) := by
      rw [show -τ = Real.log (M (lawFn s u c)) - Real.log (M g) by unfold τ shift;ring,
        Real.exp_sub,Real.exp_log hmf,Real.exp_log hmg,mul_div_cancel₀ _ hmg.ne']
    rw [hx]
  have hτ : 0 < τ + y := by
    rcases lt_or_gt_of_ne hr with hh|hh
    · rw [hshift y] at hh
      have ht : Real.exp (-(τ+y)) < 1 := (mul_lt_mul_left hmg).mp (by simpa using hh)
      linarith only [Real.exp_lt_one_iff.mp ht]
    have he' : HI.slice g (M (lawFn s u c)) y = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      exact fun x hx => (not_le.mpr hh)
        ((show M (lawFn s u c)*Real.exp (-y) ≤ g x from hx).trans (hg.M_eq.2 x))
    rw [he',delta_empty,body_vol hu (T_pos s (zero_lt_one.trans hy.1))] at hU
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (T_pos s one_pos).le ((T_strict s).monotone hy.1.le) 2) (vol_pos hu).le
    exact (not_le.mpr hD (ht.trans hU)).elim
  have hlevel (t : ℝ) (ht : 0<τ+t) :
      HI.slice g (M (lawFn s u c)) t = shell K z (Real.exp (-s*τ)*(T (-s) τ+T s t)) := by
    ext x
    rw [HI.slice,mem_setOf_eq,hshift t]
    have hw := (congrArg (fun F => M g * Real.exp (-(τ+t)) ≤ F x) hG).to_iff.trans
      (TD.level_gauge hmg hK h₀ ht)
    simpa only [shift_add] using hw
  rw [hlevel y hτ] at hU
  rw [hlevel v (by linarith only [hτ,hy.2,hv.1])] at hV

  have hp := T_pos s hτ
  rw [shift_add] at hp
  exact ⟨_,_,(T_strict s).monotone hy.1.le,(T_strict s).monotone hv.2.le,
    sub_le_sub ((T_strict s).monotone hv.1.le) ((T_strict s).monotone hy.2.le),
    hp,hU,hV⟩

def radius_err (s u D : ℝ) := D/(V₀ u*T s 1)
def shiftC (s u : ℝ) := (2+4*T s 4/sep s)/(V₀ u*T s 1)
def gapC (s : ℝ) := sep s/(T s 4+1)

theorem gap_pos (s : ℝ) : 0<gapC s :=
  div_pos (sep_pos s) (add_pos (T_pos _ (by norm_num)) one_pos)

theorem Two.solve_fit (h : Two s u d p D K z A B) (hu : 0<u) (hp : 0<p)
    (hK : PR.Solid K) (hr : 2*radius_err s u D/sep s ≤ 1/2)
    (hr' : shiftC s u*D≤1) :
    |d| ≤ shiftC s u*D ∧ gapC s ≤ 1-p*(d+A)/(p*(d+B)) := by
  have hl := T_pos s one_pos
  have hab : A ≤ B := by linarith only [h.apart,sep_pos s]
  have ht := h.pos.trans_le (mul_le_mul_of_nonneg_left (add_le_add le_rfl hab) hp.le)
  have ha := root_error hu hK hl h.lo h.pos h.first
  have hb := root_error hu hK hl (h.lo.trans hab) ht h.second
  rw [← mul_assoc] at ha hb
  have he := solve (sep_pos s) (hl.trans_le h.lo) h.apart h.hi ha hb hr
    (by convert hr' using 1; unfold shiftC;ring)
  rw [mul_div_mul_left _ _ hp.ne']
  refine ⟨he.1.trans_eq ?_,he.2⟩
  unfold shiftC
  ring

end Planar.LB
