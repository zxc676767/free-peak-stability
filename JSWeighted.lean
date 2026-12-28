import JSCompact

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem tail (hu : 0<u) (hv : u<v) (hx : 0<x) (hout : x ∉ Icc (u/2) (2*v+1)) :
    1+x^2 ≤ ((1+u^2)*4/u^2+8)*|q u v x| := by
  have he := le_abs_self (q u v x)
  unfold q at he
  rcases lt_or_ge x (u/2) with h|h
  · have hq : u^2 ≤ 4*|q u v x| := by
      unfold q
      nlinarith only [he,mul_le_mul (show u/2 ≤ u-x by linarith)
        (show u/2 ≤ v-x by linarith) (by positivity) (by linarith)]
    refine le_trans (b:=(1+u^2)*4/u^2*|q u v x|) ?_
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (abs_nonneg _))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0<u^2)]
    have hl : x^2 ≤ u^2 := by gcongr;linarith
    exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl hl) (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hq (by positivity : 0≤1+u^2)).trans_eq (by ring))
  have h' : 2*v+1<x := lt_of_not_ge (fun hh => hout ⟨h,hh⟩)
  refine le_trans (b:=8*|q u v x|) ?_
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (abs_nonneg _))
  unfold q
  nlinarith only [he,mul_le_mul (show x/2 ≤ x-u by linarith)
    (show x/2 ≤ x-v by linarith) (by positivity) (by linarith),
    pow_le_pow_left₀ zero_le_one (show 1≤x by linarith) 2]

theorem weighted (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hu : 0<u) (hv : u<v) :
    ∃ A > 0, ∀ {F G}, Cross s u v F G → weight n F G ≤ A*delta n u v F G := by
  obtain ⟨A,hA,he⟩ := compact hn hs (half_pos hu) (half_lt_self hu).le hv
    (show v≤2*v+1 by linarith)
  let B := (1+u^2)*4/u^2+8
  let P := fun y : ℝ => Real.exp (-y)*(1+y^2)
  have hi : IntegrableOn P (Ioi 0) := by
    simpa only [IntegrableOn,P,mul_add,pow_zero,mul_one,Pi.add_apply] using
      (unit_integrable 0).add (unit_integrable 2)
  have hP (y : ℝ) : 0≤P y := by dsimp [P];positivity
  have hP' := integral_nonneg (f:=P) (μ:=volume.restrict (Ioi (0:ℝ))) hP
  have hb : 0<B := by unfold B;positivity
  refine ⟨B+A*(∫ y in Ioi (0:ℝ),P y),by positivity,?_⟩
  intro F G H
  have hd := delta_nn n u v F G
  have hj := delta_int hs H.first H.second u v
  have hc : IntegrableOn (fun y => B*(|diff n F G y| * |q u v y|)) (Ioi 0) := hj.const_mul B
  have hw : IntegrableOn (fun y => (A*delta n u v F G)*P y) (Ioi 0) := hi.const_mul _
  refine le_trans (b:=∫ y in Ioi (0:ℝ),B*(|diff n F G y| * |q u v y|)+(A*delta n u v F G)*P y) ?_ ?_
  · apply integral_mono_ae (weight_int hs H.first H.second) (hc.add hw)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Pi.add_apply]
    by_cases hy : x ∈ Icc (u/2) (2*v+1)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [diff,abs_mul,abs_of_pos (Real.exp_pos _)]
      dsimp only [P]
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he H x hy)
        (Real.exp_pos _).le) (by positivity : (0:ℝ) ≤ 1+x^2)) ?_
      exact le_of_eq (by ring)
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (mul_nonneg hA.le hd) (hP x))
    exact (mul_le_mul_of_nonneg_left (tail hu hv hx hy) (abs_nonneg (diff n F G x))).trans_eq
      (by unfold B;ring)
  rw [integral_add hc hw,integral_const_mul,integral_const_mul]
  unfold delta
  exact le_of_eq (by ring)

end Planar.JS
