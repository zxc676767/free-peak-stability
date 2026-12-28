import QPSeries

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {R T : Measure ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


variable {A : ℕ → Type} [∀ i, MeasurableSpace (A i)]
def replaceAt (j : ℕ) (z : ((i : ℕ) → A i) × A j) := Function.update z.1 j z.2

theorem replace_mp (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)] (j : ℕ) :
    MeasurePreserving (replaceAt j) ((Measure.infinitePi μ).prod (μ j)) (Measure.infinitePi μ) := by
  have hm : Measurable (replaceAt (A:=A) j) := by
    apply measurable_pi_lambda
    intro i
    by_cases he : i=j
    · subst i;simp [replaceAt,measurable_snd]
    · simp only [replaceAt,Function.update_of_ne he]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm,Measure.eq_infinitePi μ ?_⟩
  intro s t ht
  have hs : MeasurableSet (Set.pi (↑s) t) :=
    MeasurableSet.pi s.countable_toSet ht
  rw [Measure.map_apply hm hs]
  by_cases h : j ∈ s
  · have e : replaceAt j ⁻¹' (Set.pi (↑s) t) =
        (Set.pi (↑(s.erase j)) t) ×ˢ t j := by
      ext z
      simp only [mem_preimage,replaceAt,Set.mem_pi,Finset.mem_coe,mem_prod,Finset.mem_erase]
      constructor
      · intro hz
        exact ⟨fun i hi => by simpa [Function.update_of_ne hi.1] using hz i hi.2,
          by simpa using hz j h⟩
      rintro ⟨hz,hj⟩ i hi
      by_cases he : i=j
      · subst i;simpa
      rw [Function.update_of_ne he]
      exact hz i ⟨he,hi⟩
    rw [e,Measure.prod_prod,Measure.infinitePi_pi μ (fun i hi => ht i (Finset.mem_erase.mp hi).2),
      mul_comm,Finset.mul_prod_erase s (fun i => μ i (t i)) h]
  · have e : replaceAt j ⁻¹' (Set.pi (↑s) t) = (Set.pi (↑s) t) ×ˢ (univ : Set (A j)) := by
      ext z
      simp only [mem_preimage,replaceAt,Set.mem_pi,Finset.mem_coe,mem_prod,mem_univ,and_true]
      have hx : ∀ i ∈ s, i ≠ j := fun _ hi e => h (e ▸ hi)
      constructor <;> intro hz i hi <;> simpa [Function.update_of_ne (hx i hi)] using hz i hi
    rw [e,Measure.prod_prod,Measure.infinitePi_pi μ ht,measure_univ,mul_one]

theorem joint (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)] (j : ℕ)
    {D E : Type} [MeasurableSpace D] [MeasurableSpace E]
    {f : ((i : ℕ) → A i) → D} {g : A j → E} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ z y, f (Function.update z j y) = f z) :
    (Measure.infinitePi μ).map (fun z => (f z,g (z j))) =
      ((Measure.infinitePi μ).map f).prod ((μ j).map g) := by
  have H := replace_mp μ j
  have F : MeasurePreserving f (Measure.infinitePi μ) _ := ⟨hf,rfl⟩
  have G : MeasurePreserving g (μ j) _ := ⟨hg,rfl⟩
  conv_lhs => rw [← H.map_eq,Measure.map_map (show Measurable (fun z => (f z,g (z j))) from hf.prodMk (hg.comp (measurable_pi_apply j))) H.measurable]
  rw [← (F.prod G).map_eq]
  congr 1
  funext z
  simp [replaceAt,h,Prod.map]

end Planar.JP
