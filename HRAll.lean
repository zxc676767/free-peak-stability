import HRCompare
import BLIdentify
import BLUniform

/-! Full range of means and orders, including the Shannon convention
at one. At either endpoint of the mean interval all information laws
are identical. In the interior both extremizers have prescribed peak. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.HR
open Dimension ND CX BL
variable {n : ℕ} {s q m a c k : ℝ} {f g l u : Space n → ℝ} {P : Prop}

theorem OrderAt.iff (h : OrderAt f g q P) {Q : Prop} (he : P ↔ Q) : OrderAt f g q Q :=
  ⟨h.Y_le,h.Y_eq.trans he,h.Z_le,h.Z_eq.trans he,h.gap_le,h.gap_ge,h.gap_eq.trans he⟩

theorem tied (h : P) (hy : momentY f q = momentY g q) (hz : momentZ f q = momentZ g q)
    (hg : gap f q = gap g q) : OrderAt f g q P :=
  ⟨hy.le,iff_of_true hy h,hz.le,iff_of_true hz h,fun _ => hg.le,fun _ => hg.ge,iff_of_true hg h⟩

theorem order_one (hf : Law s f) (hg : Law s g) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (he : mean f = mean g) : OrderAt f g 1 ((1:ℝ) = 1 ∨ infoLaw f = infoLaw g) := by
  obtain ⟨a,b,_⟩ := at_one hf hn hs
  obtain ⟨c,d,_⟩ := at_one hg hn hs
  exact tied (Or.inl rfl) (a.trans c.symm) (b.trans d.symm)
    (by rw [gap_one hf hn hs,gap_one hg hn hs,he])

theorem same_order (hf : Law s f) (hg : Law s g) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (he : mean f = mean g) (hi : infoLaw f = infoLaw g) (hq : max 0 (-(n:ℝ)*s) < q) :
    OrderAt f g q (q = 1 ∨ infoLaw f = infoLaw g) := by
  by_cases hq' : q = 1
  · subst q; exact order_one hf hg hn hs he
  have hm : Measurable (fun t : ℝ => Real.exp ((1-q)*t)) := by fun_prop
  have hy : momentY f q = momentY g q := by
    have hh := congrArg (fun P : Measure ℝ => ∫ t, Real.exp ((1-q)*t) ∂P) hi
    dsimp only [infoLaw] at hh
    rw [integral_map (info_meas hf).aemeasurable hm.aestronglyMeasurable,
      integral_map (info_meas hg).aemeasurable hm.aestronglyMeasurable] at hh
    exact hh
  have hp := (max_lt_iff.mp hq).1
  exact tied (Or.inr hi) hy (by rw [Z_eq_Y hf hp,Z_eq_Y hg hp,hy])
    (by rw [gap_Y hf hn hs hq hq',gap_Y hg hn hs hq hq',hy])

theorem edge_same (hf : Law s f) (hg : Law s g) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (h₁ : mean f = m) (h₂ : mean g = m) (he : m = 0 ∨ m = Center.mu n s) :
    infoLaw f = infoLaw g := by
  rw [infoLaw,infoLaw]
  rcases he with rfl|rfl
  · letI := hf.sampling_prob
    letI := hg.sampling_prob
    rw [Measure.map_congr ((zero_mean hf hn hs).mp h₁),
      Measure.map_congr ((zero_mean hg hn hs).mp h₂)]
    change (sampling f).map (fun _ => (0:ℝ)) = (sampling g).map (fun _ => (0:ℝ))
    simp
  rw [(hf.mean_iff_map hn hs).mp h₁,(hg.mean_iff_map hn hs).mp h₂]

theorem all_orders (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hk : 0 < k)
    (hm : m ∈ Icc 0 (Center.mu n s)) :
    ∃ l u : Space n → ℝ,
      (Law s l ∧ M l = k ∧ mean l = m) ∧ (Law s u ∧ M u = k ∧ mean u = m) ∧
      ∀ f : Space n → ℝ, Law s f → mean f = m → ∀ q : ℝ, max 0 (-(n:ℝ)*s) < q →
        OrderAt l f q (q = 1 ∨ infoLaw l = infoLaw f) ∧
        OrderAt f u q (q = 1 ∨ infoLaw f = infoLaw u) := by
  by_cases he : m = 0 ∨ m = Center.mu n s
  · have hh : ∃ g : Space n → ℝ, Law s g ∧ M g = k ∧ mean g = m := by
      obtain ⟨⟨l,h,h₁,h₂,_⟩,⟨u,h',h₃,h₄,_⟩⟩ := BL.endpoints hn hs hk
      rcases he with rfl|rfl
      · exact ⟨l,h,h₁,h₂⟩
      exact ⟨u,h',h₃,h₄⟩
    obtain ⟨g,hg,hk',hm'⟩ := hh
    refine ⟨g,g,⟨hg,hk',hm'⟩,⟨hg,hk',hm'⟩,?_⟩
    intro f hf h q hq
    have e := edge_same hf hg hn hs h hm' he
    exact ⟨same_order hg hf hn hs (hm'.trans h.symm) e.symm hq,
      same_order hf hg hn hs (h.trans hm'.symm) e hq⟩
  have hm' : m ∈ Ioo 0 (Center.mu n s) :=
    ⟨lt_of_le_of_ne hm.1 (fun e => he (.inl e.symm)),lt_of_le_of_ne hm.2 (fun e => he (.inr e))⟩
  obtain ⟨a,c,l,u,_,_,⟨hl,hlk,hlp,hlm⟩,⟨hu,huk,hup,hum⟩,ho⟩ :=
    simultaneous hn hs hk hm'
  refine ⟨l,u,⟨hl,hlk,hlm⟩,⟨hu,huk,hum⟩,?_⟩
  intro f hf h q hq
  by_cases hq' : q = 1
  · subst q
    exact ⟨order_one hl hf hn hs (hlm.trans h.symm),order_one hf hu hn hs (h.trans hum.symm)⟩
  obtain ⟨h₁,h₂⟩ := ho f hf h q hq hq'
  refine ⟨h₁.iff ?_,h₂.iff ?_⟩
  · rw [or_iff_right hq',eq_comm (a:=infoLaw l),← BL.same_law hf hl,BL.same_profile hlp]
  rw [or_iff_right hq',← BL.same_law hf hu,BL.same_profile hup]

end Planar.HR
