import TZScore

/-! Gaussian limit of the height-normalized density, also at moving
arguments. Tangent lines at the two fixed points ±1 give a common
integrable exponential envelope on the entire real line. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TZ
open Ref
variable {a b x y z : ℝ}

theorem H_error (hb : 0 < b) (hp : 0 < a+b) (hx : 0 < 1+b*T a x) :
    ∃ z, |z| ≤ |x| ∧ H a b x + x^2/2 = (score a b z + z)*x := by
  have hs : 0 < 1+b*T a (min 0 x) := by
    rcases le_total 0 x with h|h
    · simp [min_eq_left h,T_zero]
    rwa [min_eq_right h]
  have hd (t) (ht : min 0 x ≤ t) :
      HasDerivAt (fun z => H a b z + z^2/2) (score a b t+t) t := by
    convert (H_deriv hb hp (supported hb hs ht)).add (((hasDerivAt_id' t).pow 2).div_const 2)
      using 1
    norm_num
  simpa only [H_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,zero_add,sub_zero] using
    mvt_zero (x:=x) (g:=fun z => score a b z+z) hd

variable {a b X : ℕ → ℝ} {M : ℝ}

theorem H_limit (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < b n) (hs : ∀ᶠ n in atTop, 0 < a n + b n)
    (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => H (a n) (b n) (X n)) atTop (𝓝 (-(x^2)/2)) := by
  let P := fun n => 0 < b n ∧ 0 < a n+b n ∧ 0 < 1+b n*T (a n) (X n)
  have he (n : ℕ) : ∃ z, |z| ≤ |X n| ∧ (P n →
      H (a n) (b n) (X n) + X n^2/2 = (score (a n) (b n) z + z)*X n) := by
    by_cases hn : P n
    · obtain ⟨z,hz,hh⟩ := H_error hn.1 hn.2.1 hn.2.2
      exact ⟨z,hz,fun _ => hh⟩
    exact ⟨0,by simp,fun h => (hn h).elim⟩
  choose z hz ht using he
  have hu : ∀ᶠ n in atTop, |X n| ≤ |x|+1 := hx.abs.eventually_le_const (by linarith)
  have hv : ∀ᶠ n in atTop, |z n| ≤ |x|+1 := hu.mono (fun n h => (hz n).trans h)
  have hl := ((score_error ha hb hv).mul hx).sub ((hx.pow 2).div_const 2)
  rw [zero_mul,zero_sub,← neg_div] at hl
  apply hl.congr'
  filter_upwards [hp,hs,den_event ha hb hx] with n h₁ h₂ h₃
  exact sub_eq_of_eq_add (ht n ⟨h₁,h₂,h₃⟩).symm

theorem E_move (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < b n) (hs : ∀ᶠ n in atTop, 0 < a n + b n)
    (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => E (a n) (b n) (X n)) atTop (𝓝 (Real.exp (-(x^2)/2))) := by
  apply (H_limit ha hb hp hs hx).rexp.congr'
  filter_upwards [den_event ha hb hx] with n hn
  exact (E_exp hn).symm

theorem E_limit (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < b n) (hs : ∀ᶠ n in atTop, 0 < a n + b n) (x : ℝ) :
    Tendsto (fun n => E (a n) (b n) x) atTop (𝓝 (Real.exp (-(x^2)/2))) :=
  E_move ha hb hp hs tendsto_const_nhds

theorem E_bound (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < b n) (hs : ∀ᶠ n in atTop, 0 < a n + b n) :
    ∀ᶠ n in atTop, ∀ x : ℝ, E (a n) (b n) x ≤ Real.exp (1-|x|/2) := by
  have h₁ := den_event ha hb (tendsto_const_nhds (x:=(1:ℝ)))
  have h₂ := den_event ha hb (tendsto_const_nhds (x:=(-1:ℝ)))
  have h₃ := (score_limit ha hb 1).eventually_le_const (by norm_num : -(1:ℝ) < -(1/2))
  have h₄ := (score_limit ha hb (-1)).eventually_const_le (by norm_num : (1:ℝ)/2 < -(-1))
  filter_upwards [hp,hs,h₁,h₂,h₃,h₄] with n hn hs h₁ h₂ h₃ h₄
  exact envelope hn hs h₁ h₂ h₃ h₄

end Planar.TZ
