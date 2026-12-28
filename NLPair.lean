import NLResult

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NL
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}

/-- The geometric feasible set for the two prescribed logarithmic levels. -/
structure Pair (s u v : ℝ) (A B : Set (Space n)) : Prop where
  first : PR.Solid A
  last : PR.Solid B
  nested : A ⊆ B
  start : (sectionAt s u v A B 0).Nonempty

theorem actual (hf : Law s f) (hu : 0<u) (hv : u<v) :
    Pair s u v (level f u) (level f v) :=
  ⟨PR.level_solid hf hu,PR.level_solid hf (hu.trans hv),PR.nested hf hv.le,
    (from_levels hf hu hv).start⟩

theorem Pair.recovery (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hu : 0<u) (hv : u<v)
    (h : Pair s u v A B) :
    Law s (build s u v A B) ∧ level (build s u v A B) u=A ∧ level (build s u v A B) v=B := by
  obtain ⟨hf,_,he⟩ := build_pair hn hs hu hv h.first h.last h.nested h.start
  refine ⟨hf,?_,?_⟩
  · rw [he u hu.le,frac,sub_self,zero_div]
    ext p
    simp only [bridge_iff h.first h.last h.nested,sub_zero,one_mul,zero_mul,add_zero]
    exact ⟨from_ht h.first,fun hp L => le_ht h.first hp L⟩
  rw [he v (hu.trans hv).le,frac,div_self (sub_pos.mpr (T_strict s hv)).ne']
  ext p
  simp only [bridge_iff h.first h.last h.nested,sub_self,one_mul,zero_mul,zero_add]
  exact ⟨from_ht h.last,fun hp L => le_ht h.last hp L⟩

theorem feasible_iff (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hu : 0<u) (hv : u<v) :
    Pair s u v A B ↔ ∃ f, Law s f ∧ level f u=A ∧ level f v=B := by
  refine ⟨fun h => ⟨_,h.recovery hn hs hu hv⟩,?_⟩
  rintro ⟨f,hf,rfl,rfl⟩
  exact actual hf hu hv

theorem recon_levels (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f) (hu : 0<u) (hv : u<v) :
    level (recon s u v f) u = level f u ∧ level (recon s u v f) v = level f v :=
  ((actual hf hu hv).recovery hn hs hu hv).2

theorem idempotent (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f) (hu : 0<u) (hv : u<v) :
    recon s u v (recon s u v f) = recon s u v f := by
  obtain ⟨h₁,h₂⟩ := recon_levels hn hs hf hu hv
  rw [recon,h₁,h₂]
  rfl

theorem build_injective (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hu : 0<u) (hv : u<v)
    {D : Set (Space n)} (h : Pair s u v A B) (h' : Pair s u v C D)
    (he : build s u v A B = build s u v C D) : A=C ∧ B=D := by
  obtain ⟨_,h₁,h₂⟩ := h.recovery hn hs hu hv
  obtain ⟨_,h₃,h₄⟩ := h'.recovery hn hs hu hv
  rw [he] at h₁ h₂
  exact ⟨h₁.symm.trans h₃,h₂.symm.trans h₄⟩


theorem section_zero (hu : 0<u) (hv : u<v) :
    p∈sectionAt s u v A B 0 ↔ p∈A ∧ dilate B p (T s u/T s v) ⊆ A := by
  have hu' := T_pos s hu
  have hv' := T_pos s (hu.trans hv)
  have hd := sub_pos.mpr (T_strict s hv)
  have he : (1-(0-T s u)/(T s v-T s u))⁻¹ = 1-T s u/T s v := by
    rw [show 1-(0-T s u)/(T s v-T s u)=T s v/(T s v-T s u) by field_simp,
      inv_div]
    field_simp
  rw [sectionAt,bridge,if_pos (div_neg_of_neg_of_pos (sub_neg.mpr hu') hd),
    mem_inter_iff,he]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro hp _ ⟨q,hq,rfl⟩
    simpa only [hom,sub_sub_cancel,add_comm ((1-T s u/T s v) • p)] using hp q hq
  intro hp q hq
  rw [sub_sub_cancel,add_comm]
  exact hp ⟨q,hq,rfl⟩

theorem pair_geometric (hu : 0<u) (hv : u<v) :
    Pair s u v A B ↔ PR.Solid A ∧ PR.Solid B ∧ A⊆B ∧
      ∃ p∈A, dilate B p (T s u / T s v) ⊆ A := by
  constructor
  · rintro ⟨hA,hB,hab,p,hp⟩
    exact ⟨hA,hB,hab,p,(section_zero hu hv).mp hp⟩
  rintro ⟨hA,hB,hab,p,hp⟩
  exact ⟨hA,hB,hab,p,(section_zero hu hv).mpr hp⟩

end Planar.NL
