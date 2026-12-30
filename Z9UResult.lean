import Z9UQuantile
import Z9UCross
import Z9URatio
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.Z9U
open ND Dimension Z9R ProbabilityTheory
set_option maxHeartbeats 1100000
variable {n : ℕ} {f : Space n → ℝ} {x y a b c d t u v z : ℝ} {R : ℝ → ℝ}


/-- The first CDF gap cannot be positive before a strictly negative gap.
An increasing ratio at the point of lower density contradicts the first gap.
A nonincreasing ratio there contradicts the subsequent recovery of the CDF. -/
theorem no_cross (hn : 0 < n) (hf : Law 0 f) : NoCross (original f) (JA.law n) := by
  intro a b d ha hd hab he he'
  obtain ⟨R,h⟩ := Z9R.profile hn hf
  obtain ⟨y,hy,hy'⟩ := mismatch (d:=d) h hn hf ha hd hab he he'
  have hy₀ := ha.trans hy.1
  have hy₁ : 0 < y+d := by linarith only [hy.1,hd]
  rcases lt_or_ge (ratio R d y) (D R y) with h₁|h₁
  · obtain ⟨hd',hi⟩ := increasing (d:=d) h hn hy₀ hy₁ hy' h₁
    exact lift_impossible hn hf ha hd' he (fun _ hx hxa => hi _ hx (hxa.trans hy.1.le))
  obtain ⟨z,hz,hz'⟩ := mismatch_tail (d:=d) h hn hf (ha.trans hab) (by linarith) he'
  exact hz'.not_le (decreasing (d:=d) h hn hy₀ hy₁ hy' h₁ (hy.2.trans hz.le)).le

/-- Dispersive comparison for the original information law, including a
possible atom at zero and the case of finite upper support. -/
theorem contraction (hn : 0 < n) (hf : Law 0 f) :
    MonotoneOn (fun t => JA.quantile (JA.law (n:ℝ)) t - JA.quantile (original f) t)
      (Ioo (0:ℝ) 1) :=
  NoCross.quantile (P:=original f) (Q:=JA.law n) (no_cross hn hf) (fun _ hu => orig_quantile_nn hf hu) (gamma_zero hn)

#print axioms contraction
end Planar.Z9U
