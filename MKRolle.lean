import MTCommon
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! One Rolle step up to the right endpoint, including an infinite endpoint. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

/-- Endpoints are encoded by continuing f constantly after the right endpoint,
when finite. The starting point x may be zero. -/
structure Regular (I : Set ℝ) (f g : ℝ → ℝ) : Prop where
  cont : Continuous f
  diff : ∀ x ∈ I, HasDerivAt f (g x) x

structure EndZero (I : Set ℝ) (f : ℝ → ℝ) : Prop where
  tend : Tendsto f atTop (𝓝 0)
  stop : ∀ x > 0, x ∉ I → f x = 0

theorem Regular.gap (hf : Regular I f g) (hd : Dom I) (hx : 0 ≤ x) (hy : y ∈ I)
    (hxy : x < y) (he : f x = f y) :
    ∃ z ∈ Ioo x y, g z = 0 := by
  exact exists_hasDerivAt_eq_zero hxy hf.cont.continuousOn he
    (fun _ hz => hf.diff _ (hd.lower hy (hx.trans_lt hz.1) hz.2.le))

theorem repeat_of_limit (hf : Continuous f) (h : Tendsto f atTop (𝓝 0)) (hx : f x = 0)
    (hy : f y ≠ 0) (hxy : x < y) :
    ∃ a b, x < a ∧ a < b ∧ f a = f b ∧ f b ≠ 0 := by
  rcases lt_or_gt_of_ne hy with h'|h'
  · obtain ⟨c,hc,hc'⟩ := exists_between h'
    obtain ⟨b,hb,hbc⟩ := ((eventually_gt_atTop y).and (h.eventually (Ioi_mem_nhds hc'))).exists
    obtain ⟨u,hu,eu⟩ := intermediate_value_Ioo' hxy.le hf.continuousOn (show c ∈ Ioo (f y) (f x)
      from ⟨hc,hc'.trans_eq hx.symm⟩)
    obtain ⟨v,hv,ev⟩ := intermediate_value_Ioo hb.le hf.continuousOn
      (show c ∈ Ioo (f y) (f b) from ⟨hc,hbc⟩)
    exact ⟨u,v,hu.1,hu.2.trans hv.1,eu.trans ev.symm,ev.trans_ne hc'.ne⟩
  · obtain ⟨c,hc,hc'⟩ := exists_between h'
    obtain ⟨b,hb,hbc⟩ := ((eventually_gt_atTop y).and (h.eventually (Iio_mem_nhds hc))).exists
    obtain ⟨u,hu,eu⟩ := intermediate_value_Ioo hxy.le hf.continuousOn
      (show c ∈ Ioo (f x) (f y) from ⟨hx.trans_lt hc,hc'⟩)
    obtain ⟨v,hv,ev⟩ := intermediate_value_Ioo' hb.le hf.continuousOn
      (show c ∈ Ioo (f b) (f y) from ⟨hbc,hc'⟩)
    exact ⟨u,v,hu.1,hu.2.trans hv.1,eu.trans ev.symm,ev.trans_ne hc.ne'⟩

theorem right_of_start (hd : Dom I) (hx : x = 0 ∨ x ∈ I) : ∃ y ∈ I, x < y := by
  rcases hx with rfl|hx
  · obtain ⟨y,hy⟩ := hd.nonempty
    exact ⟨y,hy,hd.pos _ hy⟩
  exact hd.lt hx

theorem Regular.last (hf : Regular I f g) (hd : Dom I) (h : EndZero I f)
    (hx : x = 0 ∨ x ∈ I) (he : f x = 0) : ∃ z ∈ I, x < z ∧ g z = 0 := by
  have hx' : 0 ≤ x := hx.elim (fun hh => hh.ge) fun hh => (hd.pos _ hh).le
  obtain ⟨y,hy,hxy⟩ := right_of_start hd hx
  by_cases e : f y = 0
  · obtain ⟨z,hz,eg⟩ := hf.gap hd hx' hy hxy (he.trans e.symm)
    exact ⟨z,hd.lower hy (hx'.trans_lt hz.1) hz.2.le,hz.1,eg⟩
  obtain ⟨a,b,ha,hb,hf',hb'⟩ := repeat_of_limit hf.cont h.tend he e hxy
  have h₁ := hx'.trans_lt ha
  have h₂ : b ∈ I := by_contra fun hh => hb' (h.stop b (h₁.trans hb) hh)
  obtain ⟨z,hz,eg⟩ := hf.gap hd h₁.le h₂ hb hf'
  exact ⟨z,hd.lower h₂ (h₁.trans hz.1) hz.2.le,ha.trans hz.1,eg⟩

end Planar.MT

