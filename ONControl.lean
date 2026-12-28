import ONRolle
import ONVariation
import ONPoly

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

open Polynomial
variable [Fintype ι] {m : ℕ} {D : ι → Space (m+2) →L[ℝ] ℝ}
  {U V : Set (Space (m+2))} {P : Polynomial ℝ}
def size (A B : Set (Space n)) (t : ℝ) := (volume.real (segment A B t))^(1/(n:ℝ))

namespace Fan

variable (H : Fan U V D h w) (F : ∀ i, NN.Frame (D i))
include H

theorem nonnegative (ht : t∈Ioo (0:ℝ) 1) :
    0≤NN.energy F (offset h w t) (w-h) := by
  obtain ⟨p,hp⟩ := H.strict (Ioo_subset_Icc_self ht)
  exact (NN.arbitrary_origin (H.solid (Ioo_subset_Icc_self ht)) hp (H.face _ ht) F (w-h)).1

omit [Fintype ι] in
theorem size_pos (ht : t∈Icc (0:ℝ) 1) : 0<size U V t := by
  unfold size
  rw [←H.path ht]
  exact Real.rpow_pos_of_pos (H.solid ht).pos _

/-- An exact finite chord identity, including chords with endpoints at
either end of the interpolation interval. No smoothing is required. -/
theorem exact (hu : 0≤u) (hv : v≤1) (ht : t∈Ioo u v) :
    ∃ r∈Ioo u v, size U V t = chord (size U V) u v t +
      ((m+1:ℕ):ℝ)/2*(t-u)*(v-t)*size U V r*NN.energy F (offset h w r) (w-h) := by
  obtain ⟨P,_,hP⟩ := H.polynomial_path
  have hs (s) (hs : s∈Icc (0:ℝ) 1) : size U V s=radius m P s := by
    rw [size,radius,hP _ hs]
  have hp (s) (hs : s∈Icc u v) : 0<P.eval s := by
    have h := Icc_subset_Icc hu hv hs
    rw [hP _ h,←H.path h]
    exact (H.solid h).pos
  have h₁ (s) (hs : s∈Icc u v) :
      HasDerivAt (radius m P) (deriv (radius m P) s) s :=
    (radius_diff m (hp s hs)).differentiableAt.hasDerivAt
  have h₂ (s) (hs : s∈Ioo u v) :=
    radius_second m (hp s (Ioo_subset_Icc_self hs))
  obtain ⟨r,hr,he⟩ := rolle ht h₁ h₂
  have hr' : r∈Ioo (0:ℝ) 1 := ⟨hu.trans_lt hr.1,hr.2.trans_le hv⟩
  refine ⟨r,hr,?_⟩
  have ha := (ht.1.trans ht.2).le
  rw [chord,hs u ⟨hu,ha.trans hv⟩,hs v ⟨hu.trans ha,hv⟩,
    hs t ⟨hu.trans ht.1.le,ht.2.le.trans hv⟩,hs r (Ioo_subset_Icc_self hr'),
    show NN.energy F (offset h w r) (w-h)=curvature m P r from H.energy F hP hr',he,chord]
  ring

theorem gap (hu : 0≤u) (hv : v≤1) (ht : t∈Ioo u v) :
    chord (size U V) u v t≤size U V t := by
  let G := fun i => Classical.choice (NN.frame_exists (H.nonzero i))
  obtain ⟨r,hr,he⟩ := H.exact G hu hv ht
  have hr' : r∈Ioo (0:ℝ) 1 := ⟨hu.trans_lt hr.1,hr.2.trans_le hv⟩
  have hp := H.size_pos (Ioo_subset_Icc_self hr')
  have ha := H.nonnegative G hr'
  have hb := sub_pos.mpr ht.1
  have hc := sub_pos.mpr ht.2
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

end Fan

end Planar.ON
