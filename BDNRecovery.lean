import BDNScale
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

/-- A unit-volume polytope with a difference of support functions, all
represented as finite intersections of half-spaces. -/
structure Stage (A B C : Set (Space (m+2))) : Prop where
  body : PR.Solid A
  left : PR.Solid B
  right : PR.Solid C
  poly : ON.Polytope A
  polyL : ON.Polytope B
  polyR : ON.Polytope C
  unit : volume.real A=1

theorem normalized (hx : PR.Solid X) (hi : 0∈interior X) (hv : volume.real X=1)
    (hd : ∀ j, 0<δ j) (h : OR.Recovery X 0 k f E δ R) :
    ∃ S A B : ℕ → Set (Space (m+2)), (∀ j, Stage (S j) (A j) (B j)) ∧ Near X S ∧
      Tendsto (fun j => OQ.Q (S j) (A j) (B j)) atTop (𝓝 E) ∧
      Tendsto (fun j => OQ.error k (S j) (A j) (B j) 0 1 f) atTop (𝓝 0) := by
  let S := fun j => ON.segment (R j).A (R j).B (1/2)
  let r := fun j => OR.multiplier (S j)
  have ht : (1/2:ℝ)∈Ioo 0 1 := by constructor <;> norm_num
  have h₁ := fun j => (R j).G.H.left
  have h₂ := fun j => (R j).G.H.right
  have hs : ∀ j, PR.Solid (S j) := fun j => stable (h₁ j) (h₂ j) (Ioo_subset_Icc_self ht)
  have hn : Near X S := h.nearA.same h.nearB hx h₁ h₂ (Ioo_subset_Icc_self ht)
  have hr (j) : 0<r j := OR.multi_pos (hs j)
  have hu (j) := div_pos (hr j) (hd j)
  refine ⟨fun j => OR.unitBody (S j),fun j => (r j/δ j) • (R j).A,
    fun j => (r j/δ j) • (R j).B,?_,OR.unit_near hx hs hn hv,?_,?_⟩
  · intro j
    have hp : ON.Polytope (R j).A :=
      ⟨_,inferInstanceAs (Finite (R j).G.ι),_,_,(R j).G.H.endpoints.1.symm⟩
    have hq : ON.Polytope (R j).B :=
      ⟨_,inferInstanceAs (Finite (R j).G.ι),_,_,(R j).G.H.endpoints.2.symm⟩
    exact ⟨OR.unit_solid (hs j),solid_scaled (h₁ j) (hu j),solid_scaled (h₂ j) (hu j),
      OR.unit_poly (hs j) (OR.poly_segment hp hq ht),OR.poly_scale hp (hu j),
      OR.poly_scale hq (hu j),OR.unit_mass (hs j)⟩
  · exact (h.energy_limit (fun _ => ht)).congr'
      (Eventually.of_forall fun j => (scale_Q (h₁ j) (h₂ j) (hr j) (hd j) ht).symm)
  refine (h.trace _ (fun _ => ht)).congr' ?_
  filter_upwards [OQ.centers hx hi hs hn] with j hj
  exact (scale_error (hs j) hj (h₁ j) (h₂ j) (hr j) (hd j) k f).symm

end Planar.BDN
