import MAExtract

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


abbrev Velocity (n : ℕ) := Lp (Space n) 2 (volume : Measure (Space n))

variable {R E : ℝ}

theorem velocity_exists {f : Space n → Space n}
    (hc : IsCompact C) (hf : Continuous f)
    (he : (∫ x in C, ‖f x‖^2) ≤ E) :
    ∃ u : Velocity n, ‖u‖^2 ≤ E ∧ u =ᵐ[volume] C.indicator f := by
  have hp : MemLp (C.indicator f) 2 (volume : Measure (Space n)) := by
    rw [memLp_indicator_iff_restrict hc.measurableSet,
      memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
    exact (hf.norm.pow 2).continuousOn.integrableOn_compact hc
  refine ⟨hp.toLp _,?_,hp.coeFn_toLp⟩
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  refine le_trans (le_of_eq ?_) he
  rw [← integral_indicator hc.measurableSet]
  apply integral_congr_ae
  filter_upwards [hp.coeFn_toLp] with x hx
  rw [hx]
  by_cases ht : x∈C
  · rw [indicator_of_mem ht,indicator_of_mem ht]
  simp [ht]

theorem velocity_test {u : Velocity n} {f : Space n → Space n}
    (hc : MeasurableSet C) (hu : u =ᵐ[volume] C.indicator f)
    (z : Velocity n) :
    ⟪u,z⟫ = ∫ x in C, ⟪f x,z x⟫ := by
  rw [L2.inner_def,← integral_indicator hc]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx]
  by_cases ht : x∈C
  · rw [indicator_of_mem ht,indicator_of_mem ht]
  simp [ht]

theorem velocity_limit {C : ℕ → Set (Space n)} {F : ℕ → Space n → Space n}
    (hc : ∀ j, IsCompact (C j)) (hf : ∀ j, Continuous (F j))
    (he : ∀ j, (∫ x in C j, ‖F j x‖^2) ≤ E) :
    ∃ (p : ℕ → ℕ) (v : Velocity n), StrictMono p ∧
      (∫ x, ‖v x‖^2) ≤ E ∧
      ∀ z : Velocity n, Tendsto (fun j =>
        ∫ x in C (p j), ⟪F (p j) x,z x⟫)
        atTop (𝓝 (∫ x, ⟪v x,z x⟫)) := by
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  choose u hu hu' using fun j => velocity_exists (hc j) (hf j) (he j)
  have hE := (sq_nonneg _).trans (hu 0)
  have hu₁ (j) := (Real.le_sqrt (norm_nonneg _) hE).mpr (hu j)
  obtain ⟨p,v,hp,hv,hz⟩ := hilbert_extract (Real.sqrt_nonneg _) u hu₁
  refine ⟨p,v,hp,?_,?_⟩
  · have hh := (Real.le_sqrt (norm_nonneg _) hE).mp hv
    rw [← real_inner_self_eq_norm_sq,L2.inner_def] at hh
    simpa only [real_inner_self_eq_norm_sq] using hh
  intro z
  rw [← L2.inner_def]
  refine (hz z).congr' (Eventually.of_forall fun j => ?_)
  exact velocity_test (hc (p j)).measurableSet (hu' (p j)) z

theorem test_velocity {C : ℕ → Set (Space n)} {F : ℕ → Space n → Space n}
    {p : ℕ → ℕ} {v : Velocity n}
    (hm : ∀ j, MeasurableSet (C j)) (hc : ∀ j, C j ⊆ closedBall 0 R)
    (hw : ∀ z : Velocity n, Tendsto (fun j =>
      ∫ x in C (p j), ⟪F (p j) x,z x⟫)
      atTop (𝓝 (∫ x, ⟪v x,z x⟫)))
    {G : Space n → Space n →L[ℝ] ℝ} (hg : Continuous G) :
    Tendsto (fun j => ∫ x in C (p j), G x (F (p j) x))
      atTop (𝓝 (∫ x in closedBall 0 R, G x (v x))) := by
  let g := fun x => (InnerProductSpace.toDual ℝ (Space n)).symm (G x)
  have h₀ : Continuous g := (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp hg
  obtain ⟨z,_,hz⟩ := velocity_exists (isCompact_closedBall 0 R) h₀ le_rfl
  have hh (x y : Space n) : ⟪y,g x⟫ = G x y := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hl : (∫ x, ⟪v x,z x⟫) = ∫ x in closedBall 0 R, G x (v x) := by
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    rw [hx]
    by_cases ht : x∈closedBall (0:Space n) R
    · rw [indicator_of_mem ht,indicator_of_mem ht,hh]
    simp [ht]
  rw [← hl]
  refine (hw z).congr' (Eventually.of_forall fun j => ?_)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s:=C (p j)) hz,
    ae_restrict_mem (μ:=volume) (hm (p j))] with x hx hx'
  rw [hx,indicator_of_mem (hc _ hx'),hh]

end Planar.LV

