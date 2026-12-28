import LKOverlap
import KTTransfer
import JSUpper

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LK
open Dimension ND BP Ref

variable {n : ℕ} {s u v a b t C D ε : ℝ}
  {A B : Set (Space (n+1))} {f : Space (n+1) → ℝ}

open BL HG
variable {P : Set (LI.E n) → Set (LI.E n) → Prop}

abbrev Chart (n : ℕ) := LI.E n ≃L[ℝ] Space (n+1)

/-- Admissible in some volume-preserving product coordinates, which may
depend on the pair. -/
def InChart (P : Set (LI.E n) → Set (LI.E n) → Prop)
    (A B : Set (Space (n+1))) : Prop :=
  ∃ e : Chart n, MeasurePreserving e volume volume ∧ P (e ⁻¹' A) (e ⁻¹' B)

/-- Pairwise version of the quantitative midpoint estimate. -/
def BMOn (n : ℕ) (Q : Set (Space n) → Set (Space n) → Prop) (D : ℝ) : Prop :=
  ∀ A B : Set (Space n), PR.Solid A → PR.Solid B → Q A B →
    volume.real A=1 → volume.real B=1 →
    ∃ w, HG.delta (BL.shell A w 1) B ≤ D*Real.sqrt (volume.real (JS.mix A B (1/2))-1)

theorem chart_exists (n : ℕ) : ∃ e : Chart n, MeasurePreserving e volume volume := by
  letI : (volume : Measure (LI.E n)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (LI.Z n)) (volume : Measure ℝ)
  exact coordinates (E:=LI.E n) (F:=Space (n+1))
    (by simp [LI.E,LI.Z,Space,Module.finrank_prod]) (by simp [Space])

theorem Overlap.transfer (h : Overlap n P D) (hd : 0<D) :
    BMOn (n+1) (InChart P) (2*D) := by
  intro A B hA hB hP ha hb
  obtain ⟨e,he,ht⟩ := hP
  have hv (S : Set (Space (n+1))) (hS : MeasurableSet S) :
      volume.real (e ⁻¹' S) = volume.real S :=
    congrArg ENNReal.toReal (he.measure_preimage hS.nullMeasurableSet)
  have hc : IsCompact (JS.mix A B (1/2)) := (hA.compact.smul _).add (hB.compact.smul _)
  have hh : LI.middle (e ⁻¹' A) (e ⁻¹' B) ⊆ e ⁻¹' JS.mix A B (1/2) := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    change e ((1/2:ℝ) • x + (1-1/2:ℝ) • y) ∈ JS.mix A B (1/2)
    rw [map_add,map_smul,map_smul]
    exact Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy)
  have hm := (measureReal_mono (μ:=volume) hh
    (e.toHomeomorph.isCompact_preimage.mpr hc).measure_lt_top.ne).trans_eq (hv _ hc.measurableSet)

  obtain ⟨z,hz⟩ := h (e ⁻¹' A) (e ⁻¹' B)
    (e.toHomeomorph.isCompact_preimage.mpr hA.compact)
    (hA.convex.linear_preimage e.toLinearEquiv.toLinearMap)
    (e.toHomeomorph.isCompact_preimage.mpr hB.compact)
    (hB.convex.linear_preimage e.toLinearEquiv.toLinearMap) ht
    ((hv _ hA.compact.measurableSet).trans ha)
    ((hv _ hB.compact.measurableSet).trans hb)
  have heq : e ⁻¹' shell B (e z) 1 = (fun p => z+p) '' (e ⁻¹' B) := by
    ext x
    constructor
    · rintro ⟨y,hy,hxy⟩
      refine ⟨e.symm y,by simpa only [mem_preimage,e.apply_symm_apply],?_⟩
      apply e.injective
      rw [map_add,e.apply_symm_apply]
      simpa only [one_smul] using hxy
    rintro ⟨y,hy,rfl⟩
    exact ⟨e y,hy,by simp⟩
  obtain ⟨w,hw⟩ := KT.remove_dilation hA hB ha hb (e z) one_pos
  refine ⟨w,hw.trans ?_⟩
  rw [one_pow,sub_self,abs_zero,mul_zero,add_zero,
    ← hv _ (hA.compact.measurableSet.diff (shell_compact hB (e z) 1).measurableSet),
    show e ⁻¹' (A \ shell B (e z) 1) = (e ⁻¹' A) \ (e ⁻¹' shell B (e z) 1) by rfl,
    heq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub hm (le_refl (1:ℝ)))) hd.le)) (by norm_num)

/-- A product-space input for arbitrary pairs immediately supplies the
unrestricted quantitative Brunn–Minkowski hypothesis. -/
theorem Overlap.unrestricted (h : Overlap n (fun _ _ => True) D) (hd : 0<D) :
    JS.QuantitativeBM (n+1) := by
  obtain ⟨e,he⟩ := chart_exists n
  exact ⟨2*D,by positivity,fun A B ha hb => h.transfer hd A B ha hb ⟨e,he,trivial⟩⟩

theorem Beam.quantitative (h : Beam n) :
    BMOn (n+1) (InChart Parallel) (4000*2^n) := by
  rw [show (4000*2^n:ℝ)=2*(2000*2^n) by ring]
  exact h.overlap.transfer (by positivity)

end Planar.LK
