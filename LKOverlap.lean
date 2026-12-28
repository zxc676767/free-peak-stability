import LKBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LK
open Dimension ND BP Ref

variable {n : ℕ} {C D : ℝ} {A B : Set (LI.E n)}
  {P : Set (LI.E n) → Set (LI.E n) → Prop}

/-- One-sided overlap with free translation. The predicate controls only
which pairs of product bodies enter the geometric input. -/
def Overlap (n : ℕ) (P : Set (LI.E n) → Set (LI.E n) → Prop) (D : ℝ) : Prop :=
  ∀ A B : Set (LI.E n), IsCompact A → Convex ℝ A → IsCompact B → Convex ℝ B →
    P A B → volume.real A = 1 → volume.real B = 1 →
    ∃ z : LI.E n, volume.real (A \ ((fun p => z+p) '' B)) ≤
      D*Real.sqrt (volume.real (LI.middle A B)-1)

/-- Equality of projections up to a translation in the base. -/
def Parallel (A B : Set (LI.E n)) : Prop :=
  ∃ w : LI.Z n, LI.base A = (fun x => w+x) '' LI.base B

theorem Parallel.of_eq (h : LI.base A = LI.base B) : Parallel A B :=
  ⟨0,by simpa using h⟩

theorem vol_translate (A : Set (LI.E n)) (z : LI.E n) :
    volume.real ((fun x => z + x) '' A) = volume.real A := by
  have he : ((fun x => z + x) '' A) = (fun x => -z + x) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,neg_add_cancel_left] using hy
    intro hx
    exact ⟨_,hx,add_neg_cancel_left _ _⟩
  letI : (volume : Measure (LI.E n)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (LI.Z n)) (volume : Measure ℝ)
  rw [he,Measure.real,measure_preimage_add]
  rfl

theorem middle_shift (A B : Set (LI.E n)) (z : LI.E n) :
    LI.middle A ((fun x => z+x) '' B) =
      (fun x => (1-1/2:ℝ) • z+x) '' LI.middle A B := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨_,⟨b,hb,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩,?_⟩
    dsimp only
    rw [smul_add,add_left_comm]
  rintro _ ⟨_,⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩,rfl⟩
  refine ⟨_,⟨a,ha,rfl⟩,_,⟨_,⟨b,hb,rfl⟩,rfl⟩,?_⟩
  dsimp only
  rw [smul_add,add_left_comm]

theorem Beam.overlap (hq : Beam n) : Overlap n Parallel (2000*2^n) := by
  intro A B ha ca hb cb h hv hw
  obtain ⟨w,he⟩ := h
  let d : LI.E n := (w,0)
  let S := (fun x => d+x) '' B
  have hs : LI.base A = LI.base S := by
    rw [he]
    simp only [S,LI.base,image_image,d,Prod.fst_add]
  obtain ⟨z,hz⟩ := hq A S ha ca (hb.image (continuous_const.add continuous_id))
    (cb.translate d) hs hv ((vol_translate B d).trans hw)
  unfold S at hz
  rw [middle_shift,vol_translate,image_image] at hz
  exact ⟨((0:LI.Z n),z)+d,by simpa only [add_assoc] using hz⟩

end Planar.LK
