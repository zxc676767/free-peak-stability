import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
variable {m n : ℕ}

variable {P : ℕ → Measure ℝ} {μ : Measure ℝ}

theorem cdf_Ioc (hp : ∀ j, IsProbabilityMeasure (P j)) (hm : IsProbabilityMeasure μ)
    (h : ∀ x : ℝ, Tendsto (fun j => (P j).real (Iic x)) atTop (𝓝 (μ.real (Iic x))))
    (a b : ℝ) : Tendsto (fun j => (P j).real (Ioc a b)) atTop (𝓝 (μ.real (Ioc a b))) := by
  by_cases hab : a ≤ b
  · have he (ν : Measure ℝ) [IsProbabilityMeasure ν] :
        ν.real (Ioc a b) = ν.real (Iic b) - ν.real (Iic a) := by
      rw [← Iic_diff_Iic,measureReal_diff (Iic_subset_Iic.mpr hab) measurableSet_Iic]
    simpa only [he] using (h b).sub (h a)
  rw [Ioc_eq_empty_of_le (le_of_not_ge hab)]
  simp

theorem cdf_cover (hp : ∀ j, IsProbabilityMeasure (P j)) (hm : IsProbabilityMeasure μ)
    (h : ∀ x : ℝ, Tendsto (fun j => (P j).real (Iic x)) atTop (𝓝 (μ.real (Iic x))))
    {ι : Type} (t : Finset ι) (a b : ι → ℝ) :
    Tendsto (fun j => (P j).real (⋃ i ∈ t, Ioc (a i) (b i))) atTop
      (𝓝 (μ.real (⋃ i ∈ t, Ioc (a i) (b i)))) := by
  induction t using Finset.induction_on generalizing a b with
  | empty => simp
  | @insert i t _ ih =>
    let U := ⋃ j ∈ t, Ioc (a j) (b j)
    let V := Ioc (a i) (b i)
    have he : (⋃ j ∈ insert i t, Ioc (a j) (b j)) = V ∪ U := by simp [U,V]
    have hi : V ∩ U = ⋃ j ∈ t, Ioc (max (a i) (a j)) (min (b i) (b j)) := by
      simp only [U,V,inter_iUnion,Ioc_inter_Ioc]
    have hf (ν : Measure ℝ) [IsProbabilityMeasure ν] :
        ν.real (V ∪ U) = ν.real V + ν.real U - ν.real (V ∩ U) :=
      eq_sub_of_add_eq (measureReal_union_add_inter' measurableSet_Ioc)
    simp only [he,hf,hi]
    exact ((cdf_Ioc hp hm h (a i) (b i)).add (ih a b)).sub
      (ih (fun j => max (a i) (a j)) (fun j => min (b i) (b j)))

end Planar.QP
