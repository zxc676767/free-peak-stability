import QIProcess

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
variable {m n : ℕ}

theorem project_volume (f : Fin m → Fin n) (hf : Function.Injective f) :
    Measure.QuasiMeasurePreserving (fun x : Vec n => fun i => x (f i)) volume volume := by
  let e := Equiv.ofInjective f hf
  let p := fun i => i ∈ Set.range f
  letI : Fintype (Set.range f) := Subtype.fintype p
  let u := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) p
  let w := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) e.symm
  have hu := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n => ℝ) p
  have hw := volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) e.symm
  have he : (fun x : Vec n => fun i => x (f i)) = w ∘ Prod.fst ∘ u := by
    funext x i
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin m => ℝ) e.symm (u x).1 (e i)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  rw [he]
  have hz : Measure.QuasiMeasurePreserving
      (Prod.fst : (Subtype p → ℝ) × ({i // ¬p i} → ℝ) → _) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst
  exact hw.quasiMeasurePreserving.comp (hz.comp hu.quasiMeasurePreserving)

theorem projections {μ : Measure SeqR} (h : ∀ n, 0 < n → μ.map (pre n) ≪ volume)
    (m : ℕ) (ι : Fin m ↪ ℕ) : μ.map (fun x i => x (ι i)) ≪ volume := by
  let n := Finset.univ.sup ι + 1
  let f := fun i : Fin m => (⟨ι i,Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩ : Fin n)
  have hf : Function.Injective f := fun _ _ he => ι.injective (congrArg Fin.val he)
  have hu := project_volume f hf
  have hm := ((h n (Nat.succ_pos _)).map hu.measurable).trans hu.absolutelyContinuous
  rw [Measure.map_map hu.measurable (pre_meas n)] at hm
  exact hm

end Planar.QP
