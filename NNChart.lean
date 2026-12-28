import NIResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

structure Frame (f : Space (n+1) →L[ℝ] ℝ) where
  e : Chart n
  eq : ∀ x, (e x).1=f x
  jac : ℝ
  pos : 0<jac
  scale : ∀ K : Set (Space (n+1)), IsCompact K → volume.real (e '' K)=jac*volume.real K

theorem frame_exists {f : Space (n+1) →L[ℝ] ℝ} (hf : f≠0) : Nonempty (Frame f) := by
  obtain ⟨e,he,d,hd,hs⟩ := chart_exists hf
  exact ⟨e,he,d,hd,hs⟩

namespace Frame
variable (F : Frame (D i))

def coef (j : ι) := D j (F.e.symm (1,0))

def rows (j : {j // j ≠ i}) : Space n →L[ℝ] ℝ :=
  (D j).comp (F.e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (Space n)))

def ht (h : ι → ℝ) (j : {j // j ≠ i}) := h j - h i*F.coef j

theorem eq_i (a : ℝ) (x : Space n) : D i (F.e.symm (a,x)) = a := by
  rw [←F.eq,ContinuousLinearEquiv.apply_symm_apply]

theorem eq_j (j : {j // j≠i}) (a : ℝ) (x : Space n) :
    D j (F.e.symm (a,x)) = F.rows j x+a*F.coef j := by
  have he : (a,x)=(0,x)+a • ((1:ℝ),(0:Space n)) := by ext <;> simp
  rw [he,map_add,map_smul,map_add,map_smul]
  rfl

theorem section_eq (h : ι → ℝ) :
    cell F.rows (F.ht h)=slice (F.e '' cell D h) (h i) := by
  ext x
  constructor
  · intro hx
    refine ⟨_,?_,F.e.apply_symm_apply (h i,x)⟩
    intro j
    by_cases he : j=i
    · subst j; exact (F.eq_i ..).le
    exact (F.eq_j ⟨j,he⟩ _ _).trans_le (le_sub_iff_add_le.mp (hx ⟨j,he⟩))
  rintro ⟨y,hy,he⟩ j
  have ha : y=F.e.symm (h i,x) := by rw [←he,F.e.symm_apply_apply]
  subst y
  exact le_sub_iff_add_le.mpr ((F.eq_j j _ _).symm.trans_le (hy j))

theorem compact (hk : IsCompact (cell D h)) : IsCompact (cell F.rows (F.ht h)) := by
  rw [F.section_eq]
  exact slice_compact (hk.image F.e.continuous) _

theorem strict (hi : Facet D h i) :
    ∃ x : Space n, ∀ j, F.rows j x<F.ht h j := by
  obtain ⟨x,hx,hs⟩ := hi
  refine ⟨(F.e x).2,fun j => lt_sub_iff_add_lt.mpr ?_⟩
  rw [←F.eq_j,←hx,←F.eq,Prod.mk.eta,F.e.symm_apply_apply]
  exact hs _ j.2

theorem linear (h d : ι → ℝ) (t : ℝ) :
    F.ht (h+t • d)=F.ht h+t • F.ht d := by
  ext j
  simp only [ht,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def area (h : ι → ℝ) := volume.real (cell F.rows (F.ht h))/F.jac

end Frame

end Planar.NN
