import Z8BScore
import QSPhi
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B
open TG QC

variable {a : ℝ}
set_option maxHeartbeats 800000

def oddPart (a : ℝ) := Real.exp a - Real.exp (-a) - 2*a
def evenPart (a : ℝ) := Real.exp a + Real.exp (-a) - 2 - a^2

theorem oddD (a : ℝ) : HasDerivAt oddPart (evenPart a + a^2) a := by
  have h := hasDerivAt_id' a
  convert ((Real.hasDerivAt_exp a).sub h.neg.exp).sub (h.const_mul 2) using 1
  simp [evenPart]

theorem evenD (a : ℝ) : HasDerivAt evenPart (oddPart a) a := by
  have h := hasDerivAt_id' a
  convert (((Real.hasDerivAt_exp a).add h.neg.exp).sub_const 2).sub (h.pow 2) using 1
  simp [oddPart]
  ring

theorem nonneg_aux {f g : ℝ → ℝ} (ha : 0 ≤ a)
    (hf : f 0 = 0) (hd : ∀ x : ℝ, HasDerivAt f (g x) x)
    (hg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x) : 0 ≤ f a := by
  obtain ⟨x,hx,he⟩ := TZ.mvt ha (fun x _ => hd x)
  simpa only [hf,sub_zero] using (mul_nonneg (hg x hx.1) (sub_nonneg.mpr ha)).trans_eq he.symm

theorem odd_nn (ha : 0 ≤ a) : 0 ≤ oddPart a := by
  refine nonneg_aux ha (by simp [oddPart]) oddD ?_
  intro x _
  rw [evenPart]
  linarith only [Real.add_one_le_exp x,Real.add_one_le_exp (-x)]

theorem even_nn (ha : 0 ≤ a) : 0 ≤ evenPart a :=
  nonneg_aux ha (by norm_num [evenPart]) evenD (fun _ => odd_nn)

theorem odd_min (ha : 0 ≤ a) : a^3/3 ≤ oddPart a := by
  refine sub_nonneg.mp (nonneg_aux (f:=fun x => oddPart x - x^3/3)
    (g:=evenPart) ha (by simp [oddPart]) ?_ (fun _ => even_nn))
  intro x
  convert (oddD x).sub (((hasDerivAt_id' x).pow 3).div_const 3) using 1
  norm_num

theorem even_min (ha : 0 ≤ a) : a^4/12 ≤ evenPart a := by
  refine sub_nonneg.mp (nonneg_aux (f:=fun x => evenPart x - x^4/12)
    (g:=fun x => oddPart x - x^3/3) ha (by norm_num [evenPart]) ?_
    (fun _ h => sub_nonneg.mpr (odd_min h)))
  intro x
  convert (evenD x).sub (((hasDerivAt_id' x).pow 4).div_const 12) using 1
  norm_num
  ring

theorem odd_max (ha : 0 ≤ a) : oddPart a ≤ a^3/3+a*evenPart a := by
  refine sub_nonneg.mp (nonneg_aux (f:=fun x => x^3/3+x*evenPart x-oddPart x)
    (g:=fun x => x*oddPart x) ha (by simp [oddPart]) ?_
    (fun _ h => mul_nonneg h (odd_nn h)))
  intro x
  have h := hasDerivAt_id' x
  convert ((((h.pow 3).div_const 3).add (h.mul (evenD x))).sub (oddD x)) using 1
  norm_num
  ring

theorem odd_log (ha : 0 ≤ a) : 3*oddPart a ≤ a*(evenPart a + a^2) := by
  have h₁ (x) (hx : 0 ≤ x) : 0 ≤ x*(evenPart x + x^2)-oddPart x := by
    refine nonneg_aux (f:=fun t => t*(evenPart t + t^2)-oddPart t)
      (g:=fun t => t*(oddPart t + 2*t)) hx (by simp [oddPart]) ?_ ?_
    · intro t
      have h := hasDerivAt_id' t
      convert (h.mul ((evenD t).add (h.pow 2))).sub (oddD t) using 1
      norm_num
    · intro t ht
      exact mul_nonneg ht (add_nonneg (odd_nn ht) (by positivity))
  have h₂ (x) (hx : 0 ≤ x) : 0 ≤ x*oddPart x - 2*evenPart x := by
    refine nonneg_aux (f:=fun t => t*oddPart t - 2*evenPart t)
      (g:=fun t => t*(evenPart t + t^2)-oddPart t)
      hx (by norm_num [evenPart]) ?_ h₁
    intro t
    convert ((hasDerivAt_id' t).mul (oddD t)).sub ((evenD t).const_mul 2) using 1
    ring
  refine sub_nonneg.mp (nonneg_aux (f:=fun t => t*(evenPart t + t^2) - 3*oddPart t)
    (g:=fun t => t*oddPart t - 2*evenPart t) ha (by simp [oddPart]) ?_ h₂)
  intro t
  have h := hasDerivAt_id' t
  convert (h.mul ((evenD t).add (h.pow 2))).sub ((oddD t).const_mul 3) using 1
  norm_num
  ring

theorem even_log (ha : 0 ≤ a) : a*oddPart a ≤ (4+a^2)*evenPart a := by
  linarith only [mul_le_mul_of_nonneg_left (odd_max ha) ha,even_min ha]

end Planar.Z8B
