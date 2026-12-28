import ORVelocity
import ORChange
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON
variable {k : ℕ} {ξ : Space (m+2)}

open OP
variable {M d g l z' : ℝ} {F : Dir n → ℝ}

variable {R : ℕ → Trial m}

theorem Recovery.true_trace (h : Recovery X 0 2 f E δ R)
    (hx : PR.Solid X) (hz : 0∈interior X) (hu : volume.real X=1)
    (hf : MemLp f 2 (σ (m+2))) (hzero : drift X f=0)
    (hd : ∀ j, 0<δ j) (h₀ : Tendsto δ atTop (𝓝 0)) (ht : t∈Ioo (0:ℝ) 1) :
    Tendsto (fun j => error 2 (ON.segment (unitBody (R j).A) (unitBody (R j).B) t)
      (unitBody (R j).A) (unitBody (R j).B) 0 (δ j) f) atTop (𝓝 0) := by
  have h₁ := fun j => (R j).G.H.left
  have h₂ := fun j => (R j).G.H.right
  have ha := multi_lim hx h₁ h.nearA hu
  have hb := multi_lim hx h₂ h.nearB hu
  have hc := fun j => unit_solid (h₁ j)
  have hd' := fun j => unit_solid (h₂ j)
  have hi := Ioo_subset_Icc_self ht
  have hs := fun j => stable (hc j) (hd' j) hi
  have hm := (unit_near hx h₁ h.nearA hu).same (unit_near hx h₂ h.nearB hu) hx hc hd' hi
  have hl := (tilt_lim ha hb t).1
  have hα := (ha.mul hb).div (hl.pow 2) (by norm_num)
  rw [one_mul,one_pow,div_one] at hα
  have hβ := h.offset hx hz hu hf hd h₀ ht
  rw [hzero,neg_zero] at hβ
  exact change_limit hα hβ hc hd' hs (centers hx hz hs hm) (good_two hf)
    (h.trace_unit hx hz hu ht)

/-- The relaxation for an aligned trace is attained asymptotically by
unit-volume polytopes, at every prescribed step in (0,1) tending to zero.
Both the trace and the actual excess refer to these normalized bodies. -/
theorem matched {η : ℕ → ℝ} (h : Aligned X S T H δ f) (hE : Exact X 0 2 f E)
    (hd : ∀ j, η j∈Ioo (0:ℝ) 1) (h₀ : Tendsto η atTop (𝓝 0)) :
    ∃ A B : ℕ → Set (Space (m+2)), Near X A ∧ Near X B ∧
      (∀ j, PR.Solid (A j) ∧ PR.Solid (B j) ∧ ON.Polytope (A j) ∧ ON.Polytope (B j) ∧
        volume.real (A j)=1 ∧ volume.real (B j)=1) ∧
      ∀ t∈Ioo (0:ℝ) 1,
        Tendsto (fun j => error 2 (ON.segment (A j) (B j) t) (A j) (B j) 0 (η j) f)
          atTop (𝓝 0) ∧
        Tendsto (fun j => ON.excess (A j) (B j) (η j) t) atTop (𝓝 (factor m t*E)) := by
  obtain ⟨R,hR⟩ := recovery h.body (good_two h.square) hE hd h₀
  have h₁ := fun j => (R j).G.H.left
  have h₂ := fun j => (R j).G.H.right
  refine ⟨_,_,unit_near h.body h₁ hR.nearA h.unit,unit_near h.body h₂ hR.nearB h.unit,?_,?_⟩
  · exact fun j => ⟨unit_solid (h₁ j),unit_solid (h₂ j),(R j).polytopes.1,
      (R j).polytopes.2,unit_mass (h₁ j),unit_mass (h₂ j)⟩
  intro t ht
  exact ⟨hR.true_trace h.body h.center h.unit h.square (drift_zero h) (fun j => (hd j).1) h₀ ht,
    hR.excess_limit h.body h.unit (fun j => (hd j).1) ht⟩

end Planar.OR
