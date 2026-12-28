import PLCompact

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology
namespace Planar.PL
variable {a b c x y t : ℝ} {A B C : Set ℝ} {f g h : ℝ → ℝ}

private abbrev pieces (A : Set ℝ) := {K : Set ℝ // K ⊆ A ∧ IsCompact K ∧ K.Nonempty}

private theorem pieces_nonempty (eA : A.Nonempty) : Nonempty (pieces A) := by
  obtain ⟨x,hx⟩ := eA
  exact ⟨⟨{x},singleton_subset_iff.mpr hx,isCompact_singleton,singleton_nonempty _⟩⟩

private theorem parts_vol (hA : MeasurableSet A) :
    volume A = ⨆ K : pieces A, volume K.val := by
  refine le_antisymm ?_ (iSup_le fun K => measure_mono K.property.1)
  rw [hA.measure_eq_iSup_isCompact volume]
  refine iSup_le fun K => iSup_le fun hk => iSup_le fun hc => ?_
  rcases K.eq_empty_or_nonempty with rfl|hne
  · simp
  exact le_iSup (fun K : pieces A => volume K.val) ⟨K,hk,hc,hne⟩

/-- Weighted Brunn--Minkowski in one dimension. No measurability is
required of C, and the inequality allows infinite volumes. -/
theorem bm (ha : 0 < a) (hb : 0 < b) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (eA : A.Nonempty) (eB : B.Nonempty)
    (H : ∀ x ∈ A, ∀ y ∈ B, a*x+b*y ∈ C) :
    ENNReal.ofReal a * volume A + ENNReal.ofReal b * volume B ≤ volume C := by
  haveI := pieces_nonempty eA
  haveI := pieces_nonempty eB
  rw [parts_vol hA,parts_vol hB,ENNReal.mul_iSup,ENNReal.mul_iSup,ENNReal.iSup_add]
  refine iSup_le fun K => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun J => bm_compact ha hb K.property.2.1 J.property.2.1
    K.property.2.2 J.property.2.2 ?_
  exact fun x hx y hy => H x (K.property.1 hx) y (J.property.1 hy)

end Planar.PL
