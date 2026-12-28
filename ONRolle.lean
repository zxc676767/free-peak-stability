import ONRoot

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

def chord (f : ℝ → ℝ) (u v t : ℝ) := ((v-t)*f u+(t-u)*f v)/(v-u)

theorem rolle {f f₁ f₂ : ℝ → ℝ} (h : t∈Ioo u v)
    (h₁ : ∀ s∈Icc u v, HasDerivAt f (f₁ s) s)
    (h₂ : ∀ s∈Ioo u v, HasDerivAt f₁ (f₂ s) s) :
    ∃ r∈Ioo u v, f t=chord f u v t-(t-u)*(v-t)*f₂ r/2 := by
  have ha := sub_pos.mpr h.1
  have hb := sub_pos.mpr h.2
  have hc := sub_pos.mpr (h.1.trans h.2)
  let b := (f t-chord f u v t)/((t-u)*(v-t))
  let g := fun x => f x-chord f u v x-(x-u)*(v-x)*b
  let g₁ := fun x => f₁ x-(-1*f u+1*f v)/(v-u)-(1*(v-x)+(x-u)* -1)*b
  have hg (x) (hx : x∈Icc u v) : HasDerivAt g (g₁ x) x := by
    have hl := (hasDerivAt_id' x).const_sub v
    have hr := (hasDerivAt_id' x).sub_const u
    exact ((h₁ x hx).sub (((hl.mul_const (f u)).add (hr.mul_const (f v))).div_const _)).sub
      ((hr.mul hl).mul_const _)
  have hg₁ (x) (hx : x∈Ioo u v) : HasDerivAt g₁ (f₂ x+2*b) x := by
    have hl := (hasDerivAt_id' x).const_sub v
    have hr := (hasDerivAt_id' x).sub_const u
    convert ((h₂ x hx).sub_const ((-1*f u+1*f v)/(v-u))).sub
      (((hl.const_mul 1).add (hr.mul_const (-1))).mul_const b) using 1
    ring
  have hu : g u=0 := by
    unfold g chord
    field_simp
  have hv : g v=0 := by
    unfold g chord
    field_simp
  have ht : g t=0 := by
    unfold g b
    rw [mul_div_cancel₀ _ (mul_pos ha hb).ne',sub_self]
  have H : ContinuousOn g (Icc u v) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_zero h.1 (H.mono (Icc_subset_Icc_right h.2.le))
    (hu.trans ht.symm) (fun a ha => hg a ⟨ha.1.le,(ha.2.trans h.2).le⟩)
  obtain ⟨y,hy,hf⟩ := exists_hasDerivAt_eq_zero h.2 (H.mono (Icc_subset_Icc_left h.1.le))
    (ht.trans hv.symm) (fun a ha => hg a ⟨(h.1.trans ha.1).le,ha.2.le⟩)
  have hm : Icc x y ⊆ Ioo u v := fun _ he => ⟨hx.1.trans_le he.1,he.2.trans_lt hy.2⟩
  obtain ⟨r,hr,hd⟩ := exists_hasDerivAt_eq_zero (hx.2.trans hy.1)
    (fun x hx => (hg₁ x (hm hx)).continuousAt.continuousWithinAt)
    (he.trans hf.symm) (fun a ha => hg₁ a (hm (Ioo_subset_Icc_self ha)))
  refine ⟨r,hm (Ioo_subset_Icc_self hr),?_⟩
  have heq : b*((t-u)*(v-t))=f t-chord f u v t := div_mul_cancel₀ _ (mul_pos ha hb).ne'
  linarith only [heq,congrArg (fun z => z*((t-u)*(v-t))) hd]

end Planar.ON
