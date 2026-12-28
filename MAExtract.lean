import MAApprox
import MAWeakZero

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


variable {D : ℝ}

theorem field_test {u : Fields n} {f : Space n → Op n}
    (hc : MeasurableSet C) (hu : u =ᵐ[volume] C.indicator (fun x => cols (f x)))
    (z : Fields n) :
    ⟪u,z⟫ = ∫ x in C, ⟪cols (f x),z x⟫ := by
  rw [L2.inner_def,← integral_indicator hc]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx]
  by_cases ht : x∈C
  · rw [indicator_of_mem ht,indicator_of_mem ht]
  simp [ht]

theorem weak_limit {C A : ℕ → Set (Space n)}
    {X Y : ℕ → Space n → Space n} (w : ℕ → Space n) {δ : ℕ → ℝ}
    (h : ∀ j, Transport (A j) (C j) (X j) (Y j))
    (hδ : ∀ j, 0 < δ j) (ht : Tendsto δ atTop (𝓝 0))
    (he : ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2) :
    ∃ (p : ℕ → ℕ) (T : Fields n), StrictMono p ∧
      (∫ x, ‖T x‖^2) ≤ 2*D ∧
      ∀ Z : Fields n, Tendsto (fun j =>
        ∫ x in C (p j), ⟪cols (fderiv ℝ (scaled (X (p j)) (w (p j)) (δ (p j))) x), Z x⟫)
        atTop (𝓝 (∫ x, ⟪T x,Z x⟫)) := by
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  choose u hu hu' using fun j => (h j).actual_field (w j) (hδ j) (he j)
  choose v hv hv' using fun j => (h j).adjusted_field (hδ j) (he j)
  have hD := (sq_nonneg _).trans (hv 0)
  have hu₀ := (sq_nonneg _).trans (hu 0)
  have hu₁ (j) := (Real.le_sqrt (norm_nonneg _) hu₀).mpr (hu j)
  have hv₁ (j) := (Real.le_sqrt (norm_nonneg _) hD).mpr (hv j)
  obtain ⟨p,T,hp,hT,hz⟩ := hilbert_extract (Real.sqrt_nonneg _) v hv₁
  let R := Real.sqrt (2*n*D) + Real.sqrt (2*D)
  have hb (j) : ‖u j-v j‖ ≤ R := (norm_sub_le _ _).trans (add_le_add (hu₁ j) (hv₁ j))
  have hh (j) := (h j).field_error (w j) (hδ j) (he j) (hu' j) (hv' j)
  have hd : Tendsto (fun j => ∫ x, ‖(u j-v j) x‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun j => (hh j).2) ?_
    simpa only [mul_zero] using ht.const_mul (Real.sqrt n * (2*n*D))
  refine ⟨p,T,hp,?_,?_⟩
  · rw [← field_sq]
    exact (Real.le_sqrt (norm_nonneg _) hD).mp hT
  intro Z
  have he' := (weak_zero (v:=fun j => u j-v j) (by unfold R;positivity) hb
    (fun j => (hh j).1) hd Z).comp hp.tendsto_atTop
  have he'' := he'.add (hz Z)
  simp only [Function.comp_apply,inner_sub_left,sub_add_cancel,zero_add] at he''
  rw [← L2.inner_def]
  refine he''.congr' (Eventually.of_forall fun j => ?_)
  exact field_test (h (p j)).c.compact.measurableSet (hu' (p j)) Z

end Planar.LV

