import NLCost
import NLMass
import NAOrder

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NL
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}

def density (s : ℝ) (K : ℝ → Set (Space n)) := roof s (mass s K)⁻¹ K

/-- Inversion of a compact monotone flow with a closed convex graph.
The level identity includes the possibly degenerate set at the peak. -/
theorem realize (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Flow K) :
    Law s (density s K) ∧ M (density s K) = (mass s K)⁻¹ ∧
      ∀ y≥0, level (density s K) y = K (T s y) := by
  have hp := flow_mass hn hs h
  let m := (mass s K)⁻¹
  have hm : 0<m := inv_pos.mpr hp
  let F := fun y => (m * volume.real (K (T s y)))^(1/(n:ℝ))
  have h₀ : BP.moment n F 0 = 1 := by
    unfold F
    rw [flow_moment K s hn hm]
    exact inv_mul_cancel₀ hp.ne'
  have hl (y : ℝ) (hy : 0≤y) : {p | m*Real.exp (-y)≤roof s m K p} = K (T s y) :=
    Set.ext (fun _ => roof_iff h hm hy)
  have hc := roof_usc h hm s
  obtain ⟨hi,he⟩ := PR.layer_mass hm hc.measurable
    (fun p => (roof_max hm s K p).1) (fun p => (roof_max hm s K p).2)
    (fun y hy => by rw [hl y hy.le];exact h.compact _)
    (fun y hy => by
      rw [hl y hy.le]
      exact (CX.rroot (mul_nonneg hm.le measureReal_nonneg) hn).symm) h₀
  refine ⟨⟨fun p => (roof_max hm s K p).1,hi,he,hc,PR.shape_of_cost (roof_cost h hm s)⟩,
    roof_M h hm s,?_⟩
  intro y hy
  rw [level,density,roof_M h hm]
  exact hl y hy

def build (s u v : ℝ) (A B : Set (Space n)) := density s (sectionAt s u v A B)

theorem build_pair (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hu : 0<u) (hv : u<v)
    (hA : PR.Solid A) (hB : PR.Solid B) (hab : A⊆B)
    (h₀ : (sectionAt s u v A B 0).Nonempty) :
    Law s (build s u v A B) ∧ M (build s u v A B) = (mass s (sectionAt s u v A B))⁻¹ ∧
      ∀ y≥0, level (build s u v A B) y = bridge A B (frac s u v y) :=
  realize hn hs (section_flow hu hv hA hB hab h₀)

def recon (s u v : ℝ) (f : Space n → ℝ) := build s u v (level f u) (level f v)

/-- No assumption on the secant slope is required. -/
theorem reconstruct (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f) (hu : 0<u) (hv : u<v) :
    Law s (recon s u v f) ∧
      M (recon s u v f) = (mass s (sectionAt s u v (level f u) (level f v)))⁻¹ ∧
      ∀ y>0, level (recon s u v f) y = prediction s u v f y := by
  obtain ⟨hl,hM,he⟩ := realize hn hs (from_levels hf hu hv)
  refine ⟨hl,hM,fun y hy => ?_⟩
  rw [prediction,family,if_pos hy]
  exact he y hy.le

end Planar.NL
