import NRBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NR
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}

variable {α β : Form n → ℝ} {K : ℝ → Set (Space n)}

def Represent (K : ℝ → Set (Space n)) (α β : Form n → ℝ) : Prop :=
  ∀ t p, p∈K t ↔ ∀ L, L p≤α L + β L*t

theorem section_rep (huv : u<v) (hp : Pair s u v A B) :
    ∃ α β, (∀ L, 0≤β L) ∧ Represent (sectionAt s u v A B) α β := by
  let β := fun L => (ht B L-ht A L)/(T s v - T s u)
  let α := fun L => ht A L-β L*T s u
  refine ⟨α,β,fun L => div_nonneg (sub_nonneg.mpr
    (ht_mono hp.first hp.last hp.nested L)) (sub_pos.mpr (T_strict s huv)).le,?_⟩
  intro t p
  rw [sectionAt,bridge_iff hp.first hp.last hp.nested]
  apply forall_congr'
  intro L
  have he : (1-(t-T s u)/(T s v-T s u))*ht A L +
      (t-T s u)/(T s v-T s u)*ht B L = α L+β L*t := by
    unfold α β
    ring
  rw [he]

theorem Represent.countable (h : Represent K α β) :
    ∃ D : ℕ → Form n, ∀ t p, p∈K t ↔ ∀ i, D i p≤α (D i)+β (D i)*t := by
  let U := fun L : Form n => {z : ℝ × Space n | α L + β L*z.1 < L z.2}
  have ho (L : Form n) : IsOpen (U L) :=
    isOpen_lt (continuous_const.add (continuous_const.mul continuous_fst))
      (L.continuous.comp continuous_snd)
  obtain ⟨T,hT,hU⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  obtain ⟨D,hD⟩ := (hT.insert 0).exists_eq_range (insert_nonempty ..)
  refine ⟨D,fun t p => ⟨fun hp i => (h t p).mp hp (D i),?_⟩⟩
  intro hp
  apply (h t p).mpr
  intro L
  by_contra! he
  have hm : (t,p)∈⋃ i, U i := mem_iUnion.mpr ⟨L,he⟩
  rw [← hU] at hm
  obtain ⟨w,hw,hz⟩ := mem_iUnion₂.mp hm
  have hw' : w∈range D := hD ▸ (show w∈insert (0:Form n) T from mem_insert_of_mem _ hw)
  obtain ⟨j,rfl⟩ := hw'
  exact (not_lt.mpr (hp j)) hz

end Planar.NR
