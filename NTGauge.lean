import NTOuter
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NT
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}


abbrev model (s : ℝ) (C : Set (Space n)) (p : Space n) :=
  TD.gauge s (gaugePeak s C) C p

theorem model_law (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (h : PR.Solid C) (h₀ : 0∈C) (p : Space n) :
    Law s (model s C p) ∧ M (model s C p) = gaugePeak s C ∧
      BL.mean (model s C p) = Center.mu n s := by
  have hv : gaugePeak s C * volume.real C * BP.moment n (T s) 0 = 1 := by
    rw [mul_assoc,gaugePeak,inv_mul_cancel₀
      (mul_pos h.pos (BP.mass_pos (BP.T_arc s) hs)).ne']
  exact TD.gauge_law hn hs (gaugePeak_pos hs h) h h₀ hv p

theorem model_order (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (ha : PR.Solid A) (hb : PR.Solid B) (h₀ : 0∈A) (hab : A⊆B) (p : Space n)
    (y : ℝ) (hy : 0≤y) : level (model s A p) y ⊆ level (model s B p) y := by
  obtain ⟨hf,hm,_⟩ := model_law hn hs ha h₀ p
  have he := (model_law hn hs hb (hab h₀) p).2.1
  have hl (t : ℝ) (ht : 0<t) : level (model s A p) t ⊆ level (model s B p) t := by
    intro x hx
    rw [level,mem_setOf_eq,hm] at hx
    rw [level,mem_setOf_eq,he]
    have hx' : x∈BL.shell A p (T s t) :=
      (TD.level_gauge (gaugePeak_pos hs ha) ha h₀ ht).mp hx
    exact (TD.level_gauge (gaugePeak_pos hs hb) hb (hab h₀) ht).mpr (Set.image_mono hab hx')
  rcases hy.eq_or_lt with h|h
  · subst y
    intro x hx
    have hc : Continuous (fun t : ℝ => M (model s B p) * Real.exp (-t)) := by fun_prop
    refine le_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hl t ht (PR.nested hf (le_of_lt ht) hx)
  exact hl y h

theorem tv_order (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (ha : PR.Solid A) (hb : PR.Solid B) (h₀ : 0∈A) (hab : A⊆B) (p : Space n) :
    BL.tv (model s A p) (model s B p) ≤ volume.real B / volume.real A - 1 := by
  obtain ⟨hf,hm,_⟩ := model_law hn hs ha h₀ p
  obtain ⟨hg,he,_⟩ := model_law hn hs hb (hab h₀) p
  refine (NS.order_tv hf hg (model_order hn hs ha hb h₀ hab p)).trans_eq ?_
  rw [hm,he,gaugePeak,gaugePeak,inv_div_inv,mul_div_mul_right _ _
    (BP.mass_pos (BP.T_arc s) hs).ne']

theorem poly_model_approx (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (h : PR.Solid C) (h₀ : 0∈C) (p : Space n) :
    ∃ U : ℕ → Set (Space n), (∀ j, PR.Solid (U j) ∧ 0∈U j ∧ poly (U j)) ∧
      Tendsto (fun j => BL.tv (model s C p) (model s (U j) p)) atTop (𝓝 0) := by
  obtain ⟨U,hu,_,_,hv⟩ := outer h
  refine ⟨U,fun j => ⟨(hu j).1,(hu j).2.1 h₀,(hu j).2.2⟩,?_⟩
  have ht := (hv.div_const (volume.real C)).sub_const 1
  rw [div_self h.pos.ne',sub_self] at ht
  exact squeeze_zero (fun _ => FP.tv_nonneg ..)
    (fun j => tv_order hn hs h (hu j).1 h₀ (hu j).2.1 p) ht

end Planar.NT
