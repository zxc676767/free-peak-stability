import JPAll
import JPRatios
import QPCounter

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {R T : Measure ℝ} {v w a b β : ℝ} {r n k m t j i : ℕ}

variable {p : Family}

def endLaw (r : ℕ) (β : ℝ) (j : ℕ) (P : Measure ℝ) :=
  divide (plus P (plus (core (width j)) (JA.center (size r β (width j))))) ((scale r β j)^2)

theorem endpoint (h : Rate r β) (g : Series (path r β) p) (j : ℕ) :
    varN (path r β) p (endAt r j) = β*endAt r j ∧
    thirdN (path r β) p (endAt r j) = third r β (j+1) ∧
    ∃ R : Measure ℝ, IsProbabilityMeasure R ∧ Integrable (fun x => x^2) R ∧
      (∫ x, x^2 ∂R) = β * offset r j ∧ laws (path r β) p (endAt r j) = endLaw r β j R := by
  obtain ⟨R,hR⟩ := past h j
  have hd := append h le_rfl hR (full_cert h (width_pos j))
  have he : Cert (initial r β (endAt r j))
      (plus R (plus (core (width j)) (JA.center (size r β (width j)))))
      (β*endAt r j) (third r β (j+1)) := by
    rw [endAt,offset_succ,Nat.cast_add,Nat.cast_mul,mul_add,third,Finset.sum_range_succ]
    exact hd
  obtain ⟨hv,ht,hl⟩ := he.same (g.density _)
  exact ⟨hv,ht,R,hR.rprob,hR.mom.two,hR.mom.variance,by rw [endLaw,scale_sq h];exact hl⟩

theorem block_scale (h : Rate r β) (g : Series (path r β) p) :
    ∃ P : ℕ → Measure ℝ, (∀ j, IsProbabilityMeasure (P j)) ∧
      (∀ j, Integrable (fun x => x^2) (P j)) ∧
      Tendsto (fun j => (∫ x, x^2 ∂P j)/(scale r β j)^2) atTop (𝓝 0) ∧
      ∀ j, laws (path r β) p (endAt r j) = endLaw r β j (P j) := by
  choose P hp hi he hl using fun j => (endpoint h g j).2.2
  exact ⟨P,hp,hi,by simp_rw [he];exact prev_limit h,hl⟩

end Planar.JP
