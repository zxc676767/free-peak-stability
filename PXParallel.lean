import PXShape

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}

/-- Extremal geometry in an orthonormal chart. Width is the distance
between the two support lines and size is the full section length. -/
structure Parallel (S : KG.Profile A) (d p g : ℝ) : Prop where
  dist : S.width*d = 2*p
  thick : ∀ t ∈ Icc (0:ℝ) 1, d ≤ (p+g)*size S t
  pos : ∀ t ∈ Icc (0:ℝ) 1, 0 < size S t
  cap : p*(size S 0+size S 1) ≤ d
  sharp : p*(size S 0+size S 1) = d ↔ trapezoid S

theorem Parallel.aspect {S : KG.Profile A} (h : Parallel S d p g) :
    p*size S 0 ≤ g*size S 1 ∧ p*size S 1 ≤ g*size S 0 := by
  constructor
  · linarith only [h.cap,h.thick 1 (right_mem_Icc.mpr zero_le_one)]
  linarith only [h.cap,h.thick 0 (left_mem_Icc.mpr zero_le_one)]

theorem Parallel.extreme {S : KG.Profile A} (h : Parallel S d p g) :
    (p*size S 0 = g*size S 1 ↔ trapezoid S ∧ d=(p+g)*size S 1) ∧
    (p*size S 1 = g*size S 0 ↔ trapezoid S ∧ d=(p+g)*size S 0) := by
  rw [← h.sharp]
  have h₁ := h.thick 0 (left_mem_Icc.mpr zero_le_one)
  have h₂ := h.thick 1 (right_mem_Icc.mpr zero_le_one)
  have h₃ := h.cap
  constructor <;> constructor
  · intro he;constructor <;> linarith
  · rintro ⟨_,_⟩;linarith
  · intro he;constructor <;> linarith
  · rintro ⟨_,_⟩;linarith

theorem parallel (hx : PR.Solid X) (hv : volume.real X = 1)
    (ht : LX.Test X P J B L c) (hR : 0 < B c+L (-c))
    (hseg : P = segment ℝ a b) (hn : a≠b) :
    ∃ e : KG.E ≃L[ℝ] Space 2, MeasurePreserving e volume volume ∧
      (∀ z, ‖e z‖^2 = z.1^2+z.2^2) ∧ e (0,‖b-a‖)=b-a ∧
      ∃ S : KG.Profile (e ⁻¹' X), Parallel S ‖b-a‖ (B c) (L (-c)) := by
  subst P
  obtain ⟨e,he,hnorm,he'⟩ := frame (b-a)
  have hp := (LH.body hx).pre e
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)
  have ha : volume.real (e ⁻¹' X) = 1 :=
    (congrArg ENNReal.toReal (he.measure_preimage hx.compact.measurableSet.nullMeasurableSet)).trans hv
  let S := KG.profile hp.compact hp.convex (ha.symm ▸ zero_lt_one)
  have hw := (width_eq hx he hd he' ht.left S).trans (congrArg (2 * ·) ht.mass)
  have hh := split_floor ht.split hR he' hd S
  have hc := area_control S ha hw hd
  refine ⟨e,he,hnorm,he',S,hw,hh,?_,hc.1,hc.2⟩
  intro t ht
  exact pos_of_mul_pos_right (hd.trans_le (hh t ht)) hR.le

end Planar.PX
