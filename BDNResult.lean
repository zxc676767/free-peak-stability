import BDNPair
import BDNRecovery
import ORAttain
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDN
open Dimension NP OP NJ OQ
variable {n : ℕ} {K A B : Set (Space n)} {p x y : Space n} {a b : Dual n}
  {S : ℕ → Set (Space n)} {ω : Dir n} {ε : ℕ → ℝ}
open OR
variable {m k : ℕ} {X Y : Set (Space (m+2))} {r d t : ℝ}
  {f : Dir (m+2) → ℝ} {E : ℝ} {δ : ℕ → ℝ} {R : ℕ → OR.Trial m}

variable {z : Space (m+2)} {L M H : ℕ → Set (Space (m+2))}

/-- The error and energy use the original moving base S. Only the marked
comparison body is enlarged by adjoining the true moving point. -/
structure Marked (X : Set (Space (m+2))) (z : Space (m+2)) (k : ℕ) (f : Dir (m+2) → ℝ)
    (E : ℝ) (S A B : ℕ → Set (Space (m+2))) : Prop where
  coupled : Coupled X z S OQ.shrink
  stage : ∀ j, Stage (S j) (A j) (B j)
  poly : ∀ j, ON.Polytope (enlarge (S j) z (OQ.shrink j))
  mass : Tendsto (fun j => volume.real (enlarge (S j) z (OQ.shrink j))) atTop (𝓝 1)
  energy : Tendsto (fun j => OQ.Q (S j) (A j) (B j)) atTop (𝓝 E)
  trace : Tendsto (fun j => OQ.error k (S j) (A j) (B j) 0 1 f) atTop (𝓝 0)

theorem recovery (hx : PR.Solid X) (hi : 0∈interior X) (hv : volume.real X=1)
    (hz : z∈X) (hf : OQ.Good k f) (he : OR.Exact X 0 k f E) :
    ∃ S A B, Marked X z k f E S A B := by
  obtain ⟨T,hT⟩ := OR.recovery hx hf he OQ.shrink_in OQ.shrink_lim
  obtain ⟨S,A,B,hs,hn,hq,ht⟩ := normalized hx hi hv (fun j => (OQ.shrink_in j).1) hT
  obtain ⟨φ,hφ,hm⟩ := subsequence hx hi hz (fun j => (hs j).body) hn
  have hV := hm.nearP.mass hx hm.solid
  rw [hv] at hV
  exact ⟨S ∘ φ,A ∘ φ,B ∘ φ,hm,fun j => hs (φ j),hm.poly (fun j => (hs (φ j)).poly),
    hV,hq.comp hφ.tendsto_atTop,ht.comp hφ.tendsto_atTop⟩

/-- The moving-base relaxed energy and L² trace are simultaneously recovered
on a subsequence with eventually exact contact indicators almost everywhere. -/
theorem aligned (h : OP.Aligned X L M H δ f) (hz : z∈X) :
    ∃ S A B, Marked X z 2 f (OR.relaxed X f) S A B :=
  recovery h.body h.center h.unit hz (OQ.good_two h.square) (OR.attain h).2

end Planar.BDN
