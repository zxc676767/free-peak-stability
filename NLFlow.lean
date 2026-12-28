import NLGraph
import NARoot

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NL
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}

structure Flow (K : ℝ → Set (Space n)) : Prop where
  compact : ∀ t, IsCompact (K t)
  mono : Monotone K
  closed : ∀ p, IsClosed {t | p∈K t}
  mix : ∀ {x y a b : ℝ} {p q : Space n}, p∈K x → q∈K y → 0≤a → 0≤b → a+b=1 →
    a • p + b • q ∈ K (a*x+b*y)
  start : (K 0).Nonempty
  full : ∃ r>0, 0 < volume.real (K r)

theorem Flow.convex (h : Flow K) (x : ℝ) : Convex ℝ (K x) := by
  intro p hp q hq a b ha hb he
  have hm := h.mix hp hq ha hb he
  rwa [← add_mul,he,one_mul] at hm

theorem Flow.solid (h : Flow K) (hx : 0<x) : PR.Solid (K x) := by
  refine ⟨h.compact _,h.convex _,?_⟩
  obtain ⟨r,hr,hv⟩ := h.full
  rcases le_total r x with hrx|hrx
  · exact hv.trans_le (measureReal_mono (h.mono hrx) (h.compact x).measure_lt_top.ne)
  obtain ⟨z,hz⟩ := h.start
  have he : dilate (K r) z (x/r) ⊆ K x := by
    rintro _ ⟨p,hp,rfl⟩
    have hm := h.mix hp hz (div_pos hx hr).le (sub_nonneg.mpr ((div_le_one hr).mpr hrx)) (by ring)
    rw [div_mul_cancel₀ _ hr.ne',mul_zero,add_zero] at hm
    exact hm
  have hp := (show PR.Solid (K r) from ⟨h.compact _,h.convex _,hv⟩).dilation z (div_pos hx hr)
  exact hp.pos.trans_le (measureReal_mono he (h.compact x).measure_lt_top.ne)

def sectionAt (s u v : ℝ) (A B : Set (Space n)) (t : ℝ) :=
  bridge A B ((t-T s u)/(T s v-T s u))

theorem section_flow (hu : 0<u) (hv : u<v) (hA : PR.Solid A) (hB : PR.Solid B)
    (hab : A⊆B) (h₀ : (sectionAt s u v A B 0).Nonempty) :
    Flow (sectionAt s u v A B) := by
  have hp := sub_pos.mpr (T_strict s hv)
  refine ⟨fun _ => bridge_compact hA hB _,?_,?_,?_,h₀,T s u,T_pos s hu,?_⟩
  · intro x y h
    exact bridge_mono hA.convex hB.convex hab
      (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) hp.le)
  · intro p
    exact (graph_closed hA hB hab).preimage
      (show Continuous (fun t => ((t-T s u)/(T s v-T s u),p)) by fun_prop)
  · intro x y a b p q h₁ h₂ ha hb he
    have h := bridge_mix hA hB hab h₁ h₂ ha hb he
    have eq : a*((x-T s u)/(T s v-T s u))+b*((y-T s u)/(T s v-T s u)) =
        (a*x+b*y-T s u)/(T s v-T s u) := by
      rw [← mul_div_assoc,← mul_div_assoc,← add_div]
      exact congrArg (fun z => z/(T s v-T s u)) (by linarith only [congrArg (fun z => z*T s u) he])
    rw [eq] at h
    exact h
  have hm : A⊆sectionAt s u v A B (T s u) := by
    rw [sectionAt,sub_self,zero_div,bridge,if_neg (lt_irrefl _),if_neg (by norm_num)]
    exact (mid_between hB.convex hab le_rfl zero_le_one).1
  exact hA.pos.trans_le (measureReal_mono hm (bridge_compact hA hB _).measure_lt_top.ne)

theorem from_levels (hf : Law s f) (hu : 0<u) (hv : u<v) :
    Flow (sectionAt s u v (level f u) (level f v)) := by
  refine section_flow hu hv (PR.level_solid hf hu) (PR.level_solid hf (hu.trans hv))
    (PR.nested hf hv.le) ?_
  obtain ⟨p,hp⟩ := hf.attained
  have hz : p∈level f 0 := by simp [level,hp]
  let r := frac s u v 0
  have hr : r<0 := by
    unfold r frac
    rw [T_zero]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (T_pos s hu)) (sub_pos.mpr (T_strict s hv))
  have hr' : 1<1-r := by linarith
  have he : (1-r)*T s u + (1-(1-r))*T s v=T s 0 := by
    rw [sub_sub_cancel,add_comm];exact chord_id hv _
  have ht := inv_range hr'
  refine ⟨p,?_⟩
  rw [sectionAt,← T_zero s]
  change p ∈ bridge _ _ r
  rw [bridge,if_pos hr]
  exact ⟨PR.nested hf hu.le hz,hf.level_mix ht.1 (sub_nonneg.mpr ht.2)
    (by ring) (extrapolate hr' he) p hz⟩

end Planar.NL
