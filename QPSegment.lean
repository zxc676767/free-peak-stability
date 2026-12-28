import QPArrange
import QPExpo
import QEBase
import QBPartial

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


def Realizes (F : Vec t → Vec t) (c : ℝ) (m : ℕ) : Prop :=
  ∃ H : Vec t → ℝ × ℝ, MeasurePreserving H (raw t) (CX.noise.prod (QE.gamma m)) ∧
    Spec (raw t) F (fun x => QL.A c (H x).1 + (H x).2) (V c + m) (QL.third c + 2*m)

theorem segment_spec (h : Rate r β) (hn : 144 ≤ n) (ht : 0 < t) (ht' : t ≤ r*n) :
    Realizes (segment r β n ht) ((groups r t:ℝ)/D r β n) (Epartial r β n t) := by
  have hr : 0 < r := lt_trans (by decide) h.r_large
  have hd := D_pos r β (show 0 < n by omega)
  have hk : (groups r t:ℝ) ≤ (D r β n)^2 :=
    (show (groups r t:ℝ) ≤ n by exact_mod_cast groups_le hr ht').trans
      ((Real.sqrt_le_iff).mp (h.large hn)).2
  have hp := h.slots ht ht'
  obtain ⟨k,he⟩ := Nat.exists_eq_succ_of_ne_zero (groups_pos hr ht).ne'
  rw [he,Nat.cast_succ] at hk ⊢
  rw [he] at hp
  obtain ⟨p,h₀,h₁,h₂,hp⟩ := hp
  let M := Epartial r β n t
  let l := t - (k+1) - M
  have g := (latent_spec k hd hk).prod ((expo M).prod (uniform l))
  have f := g.pull (chart_sort p) (segment_sort ht p h₀ h₁ h₂ hp)
  have ha := ((mp_fst CX.noise (raw k)).prod
    ((sumE_law M).comp (mp_fst (raw M) (raw l)))).comp (chart_sort p).source
  refine ⟨_,ha,?_⟩
  simp only [add_zero] at f
  exact f

end Planar.QP
