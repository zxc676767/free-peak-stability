import BEPFlow
import BEPField
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEP
open Dimension NP NJ OP OQ BEO
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}
variable {ε : ℕ → ℝ}

variable {m : ℕ} {X : Set (Space (m+2))} {z : Space (m+2)} {f : Dir (m+2) → ℝ}
    {E : ℝ} {P A' B' : ℕ → Set (Space (m+2))}

theorem close (hf : MemLp f 2 (σ (m+2)))
    (h : BDN.Marked X z 2 f E P A' B') :
    Close (fun j => BEO.speed (P j) (A' j) (B' j)) (fun _ => f) := by
  refine strong hf (fun j => ?_) ?_
  · have hj := h.stage j
    exact (field_square hj.body (h.coupled.center j) hj.right).sub
      (field_square hj.body (h.coupled.center j) hj.left)
  simpa only [OQ.error,OQ.loss,div_one,BEO.speed,BEO.field] using h.trace

/-- Uniform convergence on bounded parameter sets for the actual recovered
support differences, with no pointwise control of the recovered speeds. -/
theorem recovery_uniform (hs : 0<1+((m+2:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hk : PR.Solid X) (hi : 0∈interior X) (hf : MemLp f 2 (σ (m+2)))
    (h : BDN.Marked X z 2 f E P A' B') (hR : 0≤R) {e : ℝ} (he : 0<e) :
    ∀ᶠ j in atTop, ∀ w : ℝ × Space (m+2), ‖w‖≤R →
      |fit s c (P j) (BEO.speed (P j) (A' j) (B' j)) (BDN.artificial (P j) z (OQ.shrink j))
        w.1 w.2 - fit s c X f (ICW.contact X z) w.1 w.2| < e :=
  (artificial hk hi h.coupled).uniform (by omega) hs hc (close hf h) hR he

/-- The fixed-price minimum for the artificial masks converges to the
minimum with the true limiting contact mask. -/
theorem recovery (hs : 0<1+((m+2:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hk : PR.Solid X) (hi : 0∈interior X) (hf : MemLp f 2 (σ (m+2)))
    (h : BDN.Marked X z 2 f E P A' B') :
    Tendsto (fun j => BEO.value s c (P j) (BEO.speed (P j) (A' j) (B' j))
      (BDN.artificial (P j) z (OQ.shrink j))) atTop (𝓝 (BEO.value s c X f (ICW.contact X z))) :=
  (artificial hk hi h.coupled).limit (by omega) hs hc (close hf h)

end Planar.BEP
