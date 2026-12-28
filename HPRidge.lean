import HPRidgeRatio

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HP
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {K P U W Y Z : V} {a b c f g h t : ℝ}

namespace Form
variable (A : Form V)
variable {L : V →ₗ[ℝ] ℝ}

def feasible (K : V) : Set (V →ₗ[ℝ] ℝ) := {L | L K = 0 ∧ ∀ W, A.Radical W → L W=0}

def score (K : V) (L : V →ₗ[ℝ] ℝ) :=
  sSup (A.ratio K L '' {W | 0<A.ridge K W W})

theorem score_eq (hk : A.B K K = 1) (hp : ∀ W, L W=A.ridge K W P) :
    A.score K L = Real.sqrt (A.ridge K P P) := by
  by_cases hn : ∃ W, 0<A.ridge K W W
  · obtain ⟨W,hW⟩ := hn
    apply le_antisymm
    · refine csSup_le ⟨_,W,hW,rfl⟩ ?_
      rintro _ ⟨Z,_,rfl⟩
      exact A.ratio_le hk hp Z
    have ht (Z : V) (hz : 0<A.ridge K Z Z) : A.ratio K L Z ≤ A.score K L := by
      refine le_csSup ⟨Real.sqrt (A.ridge K P P),?_⟩ ⟨Z,hz,rfl⟩
      rintro _ ⟨U,_,rfl⟩
      exact A.ratio_le hk hp U
    rcases (A.ridge_psd hk P).eq_or_lt with h|h
    · have hl := LinearMap.mem_ker.mp ((A.ridge_ker_iff hk P).mp h.symm)
      rw [← h,Real.sqrt_zero]
      have hx := ht W hW
      rwa [ratio,hp,A.ridge_symm K W P,hl,LinearMap.zero_apply,zero_div] at hx
    exact (A.ratio_self hk hp).ge.trans (ht P h)
  have he : {W | 0<A.ridge K W W} = ∅ := Set.eq_empty_of_forall_not_mem fun W hw => hn ⟨W,hw⟩
  have hp' : A.ridge K P P = 0 := le_antisymm (not_lt.mp (fun h => hn ⟨P,h⟩)) (A.ridge_psd hk P)
  rw [score,he,image_empty,Real.sSup_empty,hp',Real.sqrt_zero]

theorem maximizing [FiniteDimensional ℝ V] (hk : A.B K K = 1) (hl : L ∈ A.feasible K) :
    ∃ P : V, (∀ W, L W=A.ridge K W P) ∧
      A.score K L = Real.sqrt (L P) ∧
      (0<A.score K L → ∀ W, A.ratio K L W = A.score K L ↔
        ∃ t : ℝ, 0<t ∧ ∃ u : ℝ, A.Radical ((W-t • P)-u • K)) := by
  obtain ⟨P,hp⟩ := A.repr hk L hl.1 hl.2
  refine ⟨P,hp,by rw [hp,A.score_eq hk hp],?_⟩
  intro ht W
  rw [A.score_eq hk hp] at ht ⊢
  rw [← A.radius_eq hk hp]
  exact A.ratio_exact hk hp (Real.sqrt_pos.mp ht) W

theorem convex [FiniteDimensional ℝ V] (hk : A.B K K = 1) :
    ConvexOn ℝ (A.feasible K) (A.score K) := by
  have hc : Convex ℝ (A.feasible K) := by
    intro l hl r hr a b _ _ _
    refine ⟨?_,fun W hw => ?_⟩
    · simp [hl.1,hr.1]
    simp [hl.2 W hw,hr.2 W hw]
  refine ⟨hc,?_⟩
  intro l hl r hr a b ha hb he
  obtain ⟨P,hp⟩ := A.repr hk l hl.1 hl.2
  obtain ⟨Q,hq⟩ := A.repr hk r hr.1 hr.2
  obtain ⟨R,hR⟩ := A.repr hk _ (hc hl hr ha hb he).1 (hc hl hr ha hb he).2
  rw [A.score_eq hk hp,A.score_eq hk hq,A.score_eq hk hR,← A.ratio_self hk hR]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (A.ratio_le hk hp R) ha)
    (mul_le_mul_of_nonneg_left (A.ratio_le hk hq R) hb))
  simp only [ratio,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,add_div,mul_div_assoc]
  exact le_rfl

end Form

end Planar.HP
