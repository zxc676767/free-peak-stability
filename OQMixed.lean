import OQCentral
import OQShift

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

def linear (K C D : Set (Space n)) :=
  (path K D).derivative.eval 0-(path K C).derivative.eval 0

def quadratic (K C D : Set (Space n)) :=
  2*((path K D).derivative.derivative.eval 0+(path K C).derivative.derivative.eval 0-
    2*(path K (mid C D)).derivative.derivative.eval 0)

/-- Polarization at the actual base body. The direction may be given
by an entirely different pair of supports. -/
theorem variation (ha : PR.Solid A) (hb : PR.Solid B) (hc : PR.Solid C) (hd : PR.Solid D)
    (h : Diff A B C D a) (h₀ : 0<a) (ht : t∈Ioo (0:ℝ) 1) :
    linear (ON.segment A B t) C D=(path A B).derivative.eval t/a ∧
    quadratic (ON.segment A B t) C D=(path A B).derivative.derivative.eval t/a^2 := by
  let K := ON.segment A B t
  have hk : PR.Solid K := stable ha hb (Ioo_subset_Icc_self ht)
  obtain ⟨hw,hl,hr,hh⟩ := steps h₀ ht
  obtain ⟨h₁,h₂⟩ := central (stage_lim ha hb hc hd) t hw hl
  have hp := (h₁.mul hr).mul_const 2
  have hq := h₂.mul (hr.pow 2)
  have hsh := fun j hu hv => shift ha hb hc hd h h₀ ht (shrink_in j) hu hv
  have hs (j) := (shrink_in j).1
  have hx : (path K D-path K C).derivative.eval 0=(path A B).derivative.eval t/a := by
    refine first (by rw [Polynomial.eval_sub,start hk hd,start hk hc,sub_self]) hs shrink_lim ?_
    rw [show (path A B).derivative.eval t/a=(path A B).derivative.eval t*(1/(2*a))*2 by ring]
    refine hp.congr' ?_
    filter_upwards [hh] with j hj
    obtain ⟨hu,hv,_⟩ := hsh j hj.1 hj.2
    rw [Polynomial.eval_sub,hu,hv]
    dsimp only [K]
    have := hw j
    have := hs j
    field_simp
    ring
  let W := path K D+path K C-(path K (mid C D)+path K (mid C D))
  have hw₀ : W.eval 0=0 := by
    unfold W
    rw [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_add,start hk hd,start hk hc,
      start hk (middle hc hd),sub_self]
  have hq' : Tendsto (fun j => W.eval (shrink j)/shrink j^2) atTop
      (𝓝 ((path A B).derivative.derivative.eval t*(1/(2*a))^2)) := by
    refine hq.congr' ?_
    filter_upwards [hh] with j hj
    obtain ⟨hu,hv,hz⟩ := hsh j hj.1 hj.2
    unfold W
    rw [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_add,hu,hv,hz]
    dsimp only [K]
    have := hw j
    have := hs j
    field_simp
    ring
  have hy := (second hw₀ hs shrink_lim hq').2
  simp only [W,Polynomial.derivative_sub,Polynomial.derivative_add,
    Polynomial.eval_sub,Polynomial.eval_add] at hx hy
  refine ⟨hx,?_⟩
  change quadratic K C D=_
  unfold quadratic
  rw [two_mul ((path K (mid C D)).derivative.derivative.eval 0),hy]
  ring

end Planar.OQ
