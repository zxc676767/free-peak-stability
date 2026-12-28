import NLSupport

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NL
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}

theorem bridge_iff (hA : PR.Solid A) (hB : PR.Solid B) (hab : A⊆B) :
    p∈bridge A B t ↔ ∀ L : Form n, L p ≤ (1-t) * ht A L + t * ht B L := by
  by_cases h₀ : t<0
  · rw [bridge,if_pos h₀,mem_inter_iff,erosion_iff hA hB (by linarith : 1<1-t),
      sub_sub_cancel]
    refine ⟨fun h => h.2, fun h => ⟨from_ht hA ?_,h⟩⟩
    intro L
    linarith only [h L,mul_le_mul_of_nonpos_left (ht_mono hA hB hab L) h₀.le]
  by_cases h₁ : 1<t
  · rw [bridge,if_neg h₀,if_pos h₁,erosion_iff hB hA h₁]
    simp only [add_comm]
  have hₜ := le_of_not_gt h₀
  have hᵣ := sub_nonneg.mpr (le_of_not_gt h₁)
  constructor
  · rw [bridge,if_neg h₀,if_neg h₁]
    rintro ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩ L
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_ht hA hq L) hᵣ)
      (mul_le_mul_of_nonneg_left (le_ht hB hp L) hₜ)
  intro h
  apply hahn (bridge_compact hA hB t) (bridge_convex hA hB t)
  intro L
  obtain ⟨p,hp,hp'⟩ := attain hA L
  obtain ⟨q,hq,hq'⟩ := attain hB L
  rw [bridge,if_neg h₀,if_neg h₁]
  refine ⟨t • q + (1-t) • p,Set.add_mem_add (smul_mem_smul_set hq)
    (smul_mem_smul_set hp),?_⟩
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hp',hq',add_comm]
  exact h L

def graph (A B : Set (Space n)) : Set (ℝ × Space n) := {z | z.2 ∈ bridge A B z.1}

theorem graph_closed (hA : PR.Solid A) (hB : PR.Solid B) (hab : A⊆B) :
    IsClosed (graph A B) := by
  have he : graph A B = ⋂ L : Form n, {z : ℝ × Space n |
      L z.2 ≤ (1-z.1) * ht A L + z.1 * ht B L} := by
    ext z
    simp only [graph,mem_setOf_eq,mem_iInter,bridge_iff hA hB hab]
  rw [he]
  exact isClosed_iInter fun L => isClosed_le (L.continuous.comp continuous_snd)
    (show Continuous (fun z : ℝ × Space n => (1-z.1) * ht A L + z.1 * ht B L) by fun_prop)

theorem bridge_mix (hA : PR.Solid A) (hB : PR.Solid B) (hab : A⊆B)
    (hp : p∈bridge A B x) (hq : q∈bridge A B y)
    (ha : 0≤a) (hb : 0≤b) (he : a+b=1) :
    a • p + b • q ∈ bridge A B (a*x+b*y) := by
  rw [bridge_iff hA hB hab] at hp hq ⊢
  intro L
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hp L) ha,mul_le_mul_of_nonneg_left (hq L) hb,
    congrArg (fun r => r*ht A L) he]

theorem graph_convex (hA : PR.Solid A) (hB : PR.Solid B) (hab : A⊆B) :
    Convex ℝ (graph A B) :=
  fun _ hp _ hq _ _ ha hb he => bridge_mix hA hB hab hp hq ha hb he

end Planar.NL
