import NNSlab

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

namespace Frame
variable (F : Frame (D i)) {l u : {j // j ≠ i} → ℝ}

theorem slab_bound (hk : IsCompact (cell D h)) (hw : IsCompact (cell D w))
    (hd : h i≤w i) (he : ∀ j, j≠i → h j=w j)
    (hl : ∀ j, l j ≤ F.ht h j ∧ l j ≤ F.ht w j)
    (hu : ∀ j, F.ht h j ≤ u j ∧ F.ht w j ≤ u j)
    (hs : IsCompact (cell F.rows u)) :
    (w i-h i)*volume.real (cell F.rows l) ≤
      F.jac*(volume.real (cell D w)-volume.real (cell D h)) ∧
    F.jac*(volume.real (cell D w)-volume.real (cell D h)) ≤
      (w i-h i)*volume.real (cell F.rows u) := by
  obtain ⟨h₁,h₂⟩ := F.slab_sub he hl hu
  have hf : F.e '' cell D h ⊆ F.e '' cell D w :=
    image_mono (mono fun j => by by_cases hj : j=i;subst j;exact hd;exact (he _ hj).le)
  have hv (k : {j // j≠i} → ℝ) :
      volume.real (Ioc (h i) (w i) ×ˢ cell F.rows k)=(w i-h i)*volume.real (cell F.rows k) := by
    change (volume.prod volume).real _=_
    rw [measureReal_prod_prod,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hd)]
  have hu' := (hw.image F.e.continuous).measure_lt_top (μ:=volume)
  have hw' : volume.real ((F.e '' cell D w) \ (F.e '' cell D h)) =
      F.jac*(volume.real (cell D w)-volume.real (cell D h)) := by
    rw [measureReal_diff hf (hk.image F.e.continuous).measurableSet hu'.ne,
      F.scale _ hk,F.scale _ hw,mul_sub]
  rw [←hw',←hv,←hv]
  exact ⟨measureReal_mono h₁ ((measure_mono diff_subset).trans_lt hu').ne,
    measureReal_mono h₂ ((measure_mono (Set.prod_mono Ioc_subset_Icc_self (Subset.refl _))).trans_lt
      (isCompact_Icc.prod hs).measure_lt_top).ne⟩

end Frame

end Planar.NN
