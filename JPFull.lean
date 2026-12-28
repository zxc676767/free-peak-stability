import JPConcatenate
import JGEnd
import JHThird
import JAAdd

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {R T : Measure ℝ} {v w a b β : ℝ} {r n k m t j i : ℕ}

theorem add_law : AddLaw := fun hx hy => JA.center_add hx hy

def core (n : ℕ) := (JH.cond n).map (JH.centered n)
def term (r : ℕ) (β : ℝ) (n : ℕ) := JH.thirdC n + 2 * size r β n
def third (r : ℕ) (β : ℝ) (j : ℕ) := ∑ i ∈ Finset.range j, term r β (width i)

theorem core_cert (hn : 0 < n) (hk : k = n) :
    Cert (JG.law (le_of_eq hk)) (core n) (n*(1-JH.δ n)) (JH.thirdC n) := by
  subst k
  letI := JG.law_prob hn (le_refl n)
  have d := density_cert (JG.density hn (le_refl n))
  have e := JG.end_centered hn
  have e₁ : (JG.law (le_refl n)).map (QP.centered (JG.law (le_refl n)) (JG.dens n n)) =
      core n := by rw [Measure.map_congr e,JG.law_self];rfl
  have e₂ : thirdMoment (JG.law (le_refl n)) (JG.dens n n) = JH.thirdC n := by
    rw [thirdMoment,integral_congr_ae (e.pow_const 3),JG.law_self]
    exact (JH.moments hn).third
  rw [e₁,e₂,← JG.var] at d
  rwa [JG.var_end hn] at d

theorem full_cert (h : Rate r β) (hn : 0 < n) :
    Cert (part r β n (r*n)) (plus (core n) (JA.center (size r β n)))
      (β * (r * (n:ℝ))) (term r β n) := by
  have g := part_cert h hn le_rfl add_law (core_cert hn (groups_end h.r_pos n))
  rw [before_end h hn,show (n:ℝ)*(1-JH.δ n)+size r β n = β * (r * (n:ℝ)) by
    unfold size; ring] at g
  exact g

theorem empty_initial (h : Rate r β) : initial r β 0 = raw 0 := by
  letI := path_prob h
  change (path r β).map (pre 0) = _
  rw [show pre 0 = fun _ => (0:Vec 0) from funext fun _ => Subsingleton.elim _ _,
    Measure.map_const,measure_univ,one_smul]
  exact (Measure.pi_of_empty (fun _ : Fin 0 => CX.noise) (0:Vec 0)).symm

theorem past (h : Rate r β) (j : ℕ) :
    ∃ R, Cert (initial r β (offset r j)) R (β*offset r j) (third r β j) := by
  induction j with
  | zero =>
    rw [offset_zero,empty_initial h]
    simp only [Nat.cast_zero,mul_zero,third,
      Finset.range_zero,Finset.sum_empty]
    exact ⟨_,void⟩
  | succ j ih =>
    obtain ⟨R,g⟩ := ih
    rw [offset_succ,Nat.cast_add,Nat.cast_mul,mul_add,third,Finset.sum_range_succ]
    exact ⟨_,append h le_rfl g (full_cert h (width_pos j))⟩

end Planar.JP
