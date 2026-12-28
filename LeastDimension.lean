import Coordinates

/-! Minimal dimension for failure of the full extension. All dimensions
use the same density predicate and the same Euclidean integral. -/
noncomputable section
open MeasureTheory Set
namespace Planar

theorem RealLine.SDensity.LF_concave_full {s : ℝ} {f : ℝ → ℝ}
    (h : RealLine.SDensity s f) (hs : 0 < s) :
    ConcaveOn ℝ (Iio (1+s)) (fun a => Real.log (RealLine.LF s f a)) :=
  h.LF_concave_of_line hs Line.log_concave_full

namespace Dimension
open Geometry
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
def Failure (s : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∃ f : Space n → ℝ, Density s f ∧
    ¬ ConcaveOn ℝ (Iio (1+s)) (fun a => Real.log (L n s f a))

variable {s : ℝ} {n : ℕ}

theorem low (hs : 0 < s) (hn : 0 < n) (hu : n ≤ 2)
    {f : Space n → ℝ} (h : Density s f) :
    (∀ a < 1+s, 0 < L n s f a) ∧
      ConcaveOn ℝ (Iio (1+s)) (fun a => Real.log (L n s f a)) := by
  have he : n = 1 ∨ n = 2 := by omega
  rcases he with rfl|rfl
  · obtain ⟨e,he⟩ := coordinates (E:=ℝ) (F:=Space 1) (by simp [Space]) (by simp [Space])
    have g := h.pull e he
    have h₁ : RealLine.SDensity s (f ∘ e) :=
      ⟨g.nonneg,g.integrable,g.mass,g.usc,g.concave⟩
    have eq : L 1 s (f ∘ e) = RealLine.LF s (f ∘ e) := by
      ext a
      simp [L,RealLine.LF,RealLine.positive]
    rw [← h.L_pull e he,eq]
    exact ⟨fun _ ha => h₁.LF_pos hs ha,h₁.LF_concave_full hs⟩
  · obtain ⟨e,he⟩ := coordinates (E:=Plane) (F:=Space 2)
      (by simp [Space,Plane,Module.finrank_prod]) (by simp [Space])
    have g := h.pull e he
    have h₂ : Geometry.SDensity s (f ∘ e) :=
      ⟨g.nonneg,g.integrable,g.mass,g.usc,g.concave⟩
    have eq : L 2 s (f ∘ e) = Geometry.LF s (f ∘ e) := by
      ext a
      norm_num [L,Geometry.LF,Geometry.positive,show Finset.Icc (1:ℕ) 2 = {1,2} by decide]
    rw [← h.L_pull e he,eq]
    exact ⟨fun _ ha => h₂.LF_pos hs ha,h₂.LF_concave_full hs⟩

theorem high (hs : 0 < s) (hn : 3 ≤ n) :
    ∃ f : Space n → ℝ, Density s f ∧ Continuous f ∧ (∀ x, f (-x) = f x) ∧
      (∀ a < 1+s, 0 < L n s f a) ∧
      (¬ ConcaveOn ℝ (Iio (1+s)) (fun a => Real.log (L n s f a))) ∧
      L n s f (1-s*(-39/40))*L n s f (1-s*(-37/40)) /
        (L n s f (1-s*(-38/40)))^2 = 1 + 109987/2351416^2 ∧
      (∀ a ∈ Ico (1+19*s/20) (1+s),
        0 < deriv (deriv (fun t => Real.log (L n s f t))) a) := by
  letI : (volume : Measure (Geometry.X n)).IsAddHaarMeasure := by
    change ((volume : Measure Geometry.E).prod (volume : Measure (Fin (n-3) → ℝ))).IsAddHaarMeasure
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure Geometry.E)
      (volume : Measure (Fin (n-3) → ℝ))
  obtain ⟨e,he⟩ := coordinates (E:=Space n) (F:=Geometry.X n)
    (by rw [dimension_X hn];simp [Space]) (by rw [dimension_X hn];omega)
  obtain ⟨_,hnn,hi,hm,hc,_,hev,hg,hp,hfail,hcu⟩ := higher_failure hn hs
  have hf : Density s (density n s) := ⟨hnn,hi,hm,hc.upperSemicontinuous,hg⟩
  refine ⟨_,hf.pull e he,hc.comp e.continuous,fun x => by simp [hev],?_⟩
  rw [hf.L_pull e he]
  exact ⟨hp,hfail,functional_ratio hn hs,hcu⟩

theorem failure_iff (hs : 0 < s) (n : ℕ) : Failure s n ↔ 3 ≤ n := by
  constructor
  · rintro ⟨hn,f,hf,h⟩
    exact le_of_not_gt (fun hu => h (low hs hn (by omega) hf).2)
  · intro hn
    obtain ⟨f,hf,_,_,_,h,_⟩ := high hs hn
    exact ⟨by omega,f,hf,h⟩

theorem least_dimension (hs : 0 < s) :
    IsLeast {n : ℕ | Failure s n} 3 :=
  ⟨(failure_iff hs 3).mpr le_rfl,fun n h => (failure_iff hs n).mp h⟩

end Dimension
end Planar
