import LogConcavity

/-! A continuous midpoint comparison on q>1 suffices. At the join we
use the genuine derivative of log P, continuous at 1. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Pos

theorem of_mid {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 1))
    (hm : ∀ x y, 1 < x → 1 < y → f x + f y ≤ 2*f ((x+y)/2)) :
    ConcaveOn ℝ (Ioi 1) f := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  let P := fun t : ℝ => (1-t)*x + t*y
  let g := fun t : ℝ => f (P t) - ((1-t)*f x+t*f y)
  have hP : MapsTo P (Icc 0 1) (Ioi 1) := by
    intro t ht
    exact (convex_Ioi (1:ℝ)) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hg : ContinuousOn g (Icc 0 1) :=
    (hc.comp (by unfold P; fun_prop) hP).sub (by fun_prop)
  have h0 : g 0 = 0 := by simp [g,P]
  have h1 : g 1 = 0 := by simp [g,P]
  have hmid (u v : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
      g u + g v ≤ 2*g ((u+v)/2) := by
    have he : P ((u+v)/2) = (P u + P v)/2 := by unfold P;ring
    unfold g
    rw [he]
    linarith only [hm _ _ (hP hu) (hP hv)]
  obtain ⟨t,ht,hl⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hg
  have ht0 : 0 ≤ g t := by
    rcases le_total (2*t) 1 with h|h
    · have hi : 2*t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],h⟩
      have h' := hmid _ _ (left_mem_Icc.mpr zero_le_one) hi
      rw [h0,show (0+2*t)/2=t by ring] at h'
      linarith only [h',show g t ≤ g (2*t) from hl hi]
    · have hi : 2*t-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [ht.2]⟩
      have h' := hmid _ _ hi (right_mem_Icc.mpr zero_le_one)
      rw [h1,show (2*t-1+1)/2=t by ring] at h'
      linarith only [h',show g t ≤ g (2*t-1) from hl hi]
  have e := ht0.trans (show g t ≤ g b from hl ⟨hb,by linarith⟩)
  unfold g P at e
  rw [show 1-b=a by linarith] at e
  exact sub_nonneg.mp e

theorem glue {F : ℝ → ℝ}
    (hp : ∀ q : ℝ, 0 < q → 0 < F q)
    (hd : ∀ q : ℝ, 0 < q → DifferentiableAt ℝ F q)
    (hd2 : DifferentiableAt ℝ (deriv F) 1)
    (hl : ConcaveOn ℝ (Ioc (0:ℝ) 1) (fun v => Real.log (F v)))
    (hm : ∀ x y, 1 < x → 1 < y →
      Real.log (F x) + Real.log (F y) ≤ 2*Real.log (F ((x+y)/2))) :
    ConcaveOn ℝ (Ioi (0:ℝ)) (fun v => Real.log (F v)) := by
  let f := fun v => Real.log (F v)
  have df (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ f x :=
    ((hd x hx).hasDerivAt.log (hp x hx).ne').differentiableAt
  have c : ContinuousAt (deriv f) 1 :=
    (log_second ((eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).mono hd)
      hd2 (hp _ zero_lt_one)).continuousAt
  have hleft : AntitoneOn (deriv f) (Ioc 0 1) :=
    hl.antitoneOn_deriv (fun x hx => df x hx.1)
  have hright : AntitoneOn (deriv f) (Ioi 1) :=
    (of_mid (f:=f) (fun x hx => (df x (zero_lt_one.trans hx)).continuousAt.continuousWithinAt)
      hm).antitoneOn_deriv (fun x hx => df x (zero_lt_one.trans hx))
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioi _)
    (fun x hx => (df x hx).continuousAt.continuousWithinAt)
    (fun x hx => (df x (interior_subset hx)).differentiableWithinAt)
  rw [interior_Ioi]
  intro x hx y hy hxy
  rcases le_or_gt y 1 with hu|hu
  · exact hleft ⟨hx,hxy.trans hu⟩ ⟨hy,hu⟩ hxy
  rcases le_or_gt x 1 with hx'|hx'
  · refine le_trans ?_ (hleft ⟨hx,hx'⟩ ⟨zero_lt_one,le_rfl⟩ hx')
    apply ge_of_tendsto (c.continuousWithinAt (s:=Ioi 1)).tendsto
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hu).filter_mono nhdsWithin_le_nhds]
      with z hz hz'
    exact hright hz hu hz'.le
  exact hright hx' hu hxy
end Planar.Pos
