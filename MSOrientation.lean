import MSDet
import MTCommon

/-! The determinant has a constant nonzero sign on each component
of the configuration space. Components are described by relative order. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I J : Set ℝ} {R S D w : ℝ → ℝ} {η : ℕ → ℝ → ℝ}
  {m n j k : ℕ} {x y z : ℝ} {b d : Bool}

def Preserves (u v : Fin m → ℝ) := ∀ i j, u i < u j → v i < v j

variable {u v : Fin m → ℝ}

theorem Preserves.inj (h : Preserves u v) (hu : Function.Injective u) :
    Function.Injective v := by
  intro i j he
  by_contra hn
  rcases lt_or_gt_of_ne (show u i ≠ u j from fun e => hn (hu e)) with ha|ha
  · exact (h i j ha).ne he
  exact (h j i ha).ne he.symm

theorem Preserves.strict (hu : StrictMono u) (hv : StrictMono v) : Preserves u v :=
  fun _ _ h => hv (hu.lt_iff_lt.mp h)

theorem Preserves.append (h : Preserves u v)
    (hl : ∀ i, u i < x → v i < y) (hr : ∀ i, x < u i → y < v i) :
    Preserves (push u x) (push v y) := by
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp only [push_last,push_cast]
  · exact fun e => (lt_irrefl _ e).elim
  · exact hr _
  · exact hl _
  exact h _ _

def region (I : Set ℝ) (u : Fin m → ℝ) := {v | (∀ i, v i ∈ I) ∧ Preserves u v}

theorem region_convex (hd : Dom I) (u : Fin m → ℝ) : Convex ℝ (region I u) := by
  intro v hv w hw a b ha hb he
  refine ⟨fun i => hd.convex (hv.1 i) (hw.1 i) ha hb he,?_⟩
  intro i j hij
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hx := hv.2 i j hij
  have hy := hw.2 i j hij
  rcases ha.eq_or_lt with rfl|ha'
  · simp only [zero_add] at he
    simpa only [he,zero_mul,one_mul,zero_add] using hy
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha') (mul_le_mul_of_nonneg_left hy.le hb)

theorem V_preserve (h : System I n w η k) (hm : m ≤ k+1) (hi : Function.Injective u)
    (hu : ∀ i, u i ∈ I) (hv : ∀ i, v i ∈ I) (he : Preserves u v) :
    0 < V η u ↔ 0 < V η v := by
  have ha : u ∈ region I u := ⟨hu,fun _ _ h => h⟩
  have hb : v ∈ region I u := ⟨hv,he⟩
  have hc : ContinuousOn (V η) (region I u) := V_cont h hm (fun _ ht => ht.1)
  have hn : (0:ℝ) ∉ V η '' (region I u) := by
    rintro ⟨t,ht,he⟩
    exact V_ne h hm ht.1 (ht.2.inj hi) he
  have hp := (region_convex h.dom u).isPreconnected
  exact ⟨fun h₁ => lt_of_not_ge fun h₂ => hn (hp.intermediate_value hb ha hc ⟨h₂,h₁.le⟩),
    fun h₂ => lt_of_not_ge fun h₁ => hn (hp.intermediate_value ha hb hc ⟨h₁,h₂.le⟩)⟩

def orient (I : Set ℝ) (η : ℕ → ℝ → ℝ) (m : ℕ) : Prop :=
  ∃ u : Fin m → ℝ, StrictMono u ∧ (∀ i, u i ∈ I) ∧ 0 < V η u

theorem V_ordered (h : System I n w η k) (hm : m ≤ k+1)
    (hu : StrictMono u) (hi : ∀ i, u i ∈ I) :
    0 < V η u ↔ orient I η m := by
  refine ⟨fun hp => ⟨u,hu,hi,hp⟩,?_⟩
  rintro ⟨v,hv,hv',hp⟩
  exact (V_preserve h hm hu.injective hi hv' (Preserves.strict hu hv)).mpr hp

end Planar.MT
