import DimensionAnalytic
import CapSign

/-! Classification in the original Euclidean density class. All
integrability and positivity conditions follow from the hypotheses. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Dimension
variable {s : ℝ} {n : ℕ}

theorem Density.compact_support {f : Space n → ℝ} (h : Density s f) (hs : 0 < s) :
    HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (h.compact hs)
    (fun x hx => subset_closure (lt_of_le_of_ne (h.nonneg x) (Ne.symm hx)))

theorem classification (hs : 0 < s) (hn : 0 < n) :
    (∀ f : Space n → ℝ, Density s f →
       (∀ a < 1+s, IntegrableOn (fun x => (f x)^(1-a)) {x | 0 < f x} ∧ 0 < L n s f a) ∧
       AnalyticOnNhd ℝ (fun a => Real.log (L n s f a)) (Iio (1+s))) ∧
    ((∀ f : Space n → ℝ, Density s f →
      ConcaveOn ℝ (Iio (1+s)) (fun a => Real.log (L n s f a))) ↔ n ≤ 2) ∧
    ((∃ f : Space n → ℝ, Density s f ∧ Continuous f ∧ HasCompactSupport f ∧
       (∀ x, f (-x) = f x) ∧
       ¬ ConcaveOn ℝ (Iio (1+s)) (fun a => Real.log (L n s f a))) ↔ 3 ≤ n) ∧
    IsLeast {d : ℕ | Failure s d} 3 := by
  refine ⟨fun _ hf => ⟨fun _ ha => ⟨hf.power_integrable hs ha,hf.L_pos hs ha⟩,
    hf.logL_analytic hs⟩,⟨?_,fun hu _ hf => (low hs hn hu hf).2⟩,⟨?_,?_⟩,least_dimension hs⟩
  · intro h
    by_contra! hg
    obtain ⟨_,f,hf,hbad⟩ := (failure_iff hs n).mpr (by omega)
    exact hbad (h f hf)
  · rintro ⟨f,hf,_,_,_,hb⟩
    exact (failure_iff hs n).mp ⟨hn,f,hf,hb⟩
  · intro hg
    obtain ⟨f,hf,hc,he,_,hb,_⟩ := high hs hg
    exact ⟨f,hf,hc,hf.compact_support hs,he,hb⟩

end Planar.Dimension
