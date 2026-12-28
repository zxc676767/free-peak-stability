import NIBase
import BGDirection

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

open ND BG
abbrev Chart (n : ℕ) := Space (n+1) ≃L[ℝ] Split n

theorem chart_exists {f : Space (n+1) →L[ℝ] ℝ} (hf : f ≠ 0) :
    ∃ e : Chart n, (∀ x, (e x).1 = f x) ∧ ∃ d : ℝ, 0<d ∧
      ∀ K : Set (Space (n+1)), IsCompact K → volume.real (e '' K) = d*volume.real K := by
  obtain ⟨a,ha⟩ := coordinates (E:=Space (n+1)) (F:=Split n)
    (by simp [Space,Split,Module.finrank_prod, Nat.add_comm])
    (by simp [Space,Split,Module.finrank_prod])
  have hx : f.comp a.symm.toContinuousLinearMap ≠ 0 := by
    intro hz
    apply hf
    ext x
    simpa using congrArg (fun g : Split n →L[ℝ] ℝ => g (a x)) hz
  obtain ⟨b,hb⟩ := BG.direction _ hx
  let d := |LinearMap.det b.toLinearEquiv.toLinearMap|
  refine ⟨a.trans b,fun x => by simpa using hb (a x),d,abs_pos.mpr b.toLinearEquiv.isUnit_det'.ne_zero,?_⟩
  intro K hK
  have hi : volume (a '' K)=volume K := by
    rw [← ha.measure_preimage (hK.image a.continuous).measurableSet.nullMeasurableSet,
      Set.preimage_image_eq _ a.injective]
  change volume.real ((b ∘ a) '' K)=_
  rw [Set.image_comp,Measure.real,Measure.real,
    Measure.addHaar_image_continuousLinearEquiv volume b,hi,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

/-- Include the cone vertex even for an empty base. This makes
intersections of pyramids exact set equalities. -/
def cone (K : Set (Space n)) :=
  {x | x=0 ∨ ∃ t∈Icc (0:ℝ) 1, ∃ y∈K, t • y=x}

theorem compact_cone {K : Set (Space n)} (hc : IsCompact K) : IsCompact (cone K) := by
  have he : cone K = {0} ∪ (fun p : ℝ × Space n => p.1 • p.2) '' (Icc (0:ℝ) 1 ×ˢ K) := by
    ext x
    constructor
    · rintro (h|⟨t,ht,y,hy,he⟩)
      · exact Or.inl h
      exact Or.inr ⟨(t,y),⟨ht,hy⟩,he⟩
    rintro (h|⟨⟨t,y⟩,⟨ht,hy⟩,he⟩)
    · exact Or.inl h
    exact Or.inr ⟨t,ht,y,hy,he⟩
  rw [he]
  exact isCompact_singleton.union ((isCompact_Icc.prod hc).image (by fun_prop))

end Planar.NI
