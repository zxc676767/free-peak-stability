import Z9RBase
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.Z9R
open ND Dimension
set_option maxHeartbeats 1100000
variable {n : ℕ} {f : Space n → ℝ} {x y a b c t : ℝ} {R : ℝ → ℝ}

variable {μ ν : Measure ℝ}

/-- Agreement off the left endpoint, plus the same mass at the endpoint, suffices.
No local boundedness of the density at zero is required. -/
theorem ext_pos [IsFiniteMeasure μ] (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (hz : μ {0} = ν {0}) (h : ∀ a b : ℝ, 0 < a → a < b → μ (Ioc a b) = ν (Ioc a b)) :
    μ = ν := by
  have e (b : ℝ) : μ (Ioc 0 b) = ν (Ioc 0 b) := by
    let J := fun i : ℕ => Ioc (1/((i:ℝ)+1)) b
    have hm : Monotone J := by
      intro i j hij x hx
      have hg : 1/((j:ℝ)+1) ≤ 1/((i:ℝ)+1) :=
        one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hij) le_rfl)
      exact ⟨hg.trans_lt hx.1,hx.2⟩
    have he : Ioc 0 b = ⋃ i, J i := by
      ext x
      rw [mem_iUnion]
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := exists_nat_one_div_lt hx.1
        exact ⟨i,hi,hx.2⟩
      rintro ⟨i,hi⟩
      exact ⟨lt_trans (by positivity : (0:ℝ) < 1/((i:ℝ)+1)) hi.1,hi.2⟩
    rw [he,hm.measure_iUnion,hm.measure_iUnion]
    apply iSup_congr
    intro i
    rcases lt_or_ge (1/((i:ℝ)+1)) b with hi|hi
    · exact h _ b (by positivity) hi
    simp only [J,Ioc_eq_empty_of_le hi,measure_empty]
  apply Measure.ext_of_Iic
  intro b
  rcases lt_or_ge b 0 with hb|hb
  · rw [measure_mono_null (Iic_subset_Iio.mpr hb) hμ,
      measure_mono_null (Iic_subset_Iio.mpr hb) hν]
  have d : Disjoint (Iic (0:ℝ)) (Ioc 0 b) := disjoint_left.mpr
    (fun _ h₁ h₂ => not_lt_of_ge h₁ h₂.1)
  have d' : Disjoint (Iio (0:ℝ)) {0} := by simp
  have hu : Iic b = Iic 0 ∪ Ioc 0 b := by
    ext x; simp only [mem_union,mem_Iic,mem_Ioc];constructor
    · intro hx
      exact (le_or_gt x 0).imp id (fun h₁ => ⟨h₁,hx⟩)
    exact fun h₁ => h₁.elim (fun h₂ => h₂.trans hb) And.right
  have hz' : Iic (0:ℝ) = Iio 0 ∪ {0} := by
    ext x; simp [le_iff_lt_or_eq]
  rw [hu,measure_union d measurableSet_Ioc,measure_union d measurableSet_Ioc,
    hz',measure_union d' (measurableSet_singleton _),measure_union d' (measurableSet_singleton _),
    hμ,hν,hz,e]

end Planar.Z9R
