import LYContact
noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LY
open KY LD
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "S" => sphere (0:E) 1
local notation "D" => E →L[ℝ] ℝ
variable {K : LD.Profile μ} {G H : ℕ → LD.Profile μ}
  {ω : sphere (0:E) 1} {z : E →L[ℝ] ℝ} {A : ℝ} {δ : ℕ → ℝ}
  {b : ℕ → (E →L[ℝ] ℝ) → E → ℝ}


omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem slopes {U V : LD.Profile μ} {d : ℝ} {f : (E →L[ℝ] ℝ) → E → ℝ}
    {p q : E →L[ℝ] ℝ} (h : Perturb U V A d f) (hd : 0<d)
    (hu : 0<U.r ω ∧ U.r ω • ω.1 ∈ U.body)
    (hv : 0<V.r ω ∧ V.r ω • ω.1 ∈ V.body)
    (hp : Contact U ω p) (hq : q∈bodyPolar U.body)
    (he : q (V.r ω • ω.1) = 1+d*f q (V.r ω • ω.1)) :
    U.r ω*f q (V.r ω • ω.1) ≤ (V.r ω-U.r ω)/d ∧
    (V.r ω-U.r ω)/d ≤ U.r ω*f p (V.r ω • ω.1) := by
  have hb := h.cap _ hv.2 p hp.1
  have ha := hq _ hu.2
  rw [map_smul,smul_eq_mul] at he hb ha
  rw [le_div_iff₀ hd,div_le_iff₀ hd]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha hv.1.le,
      congrArg (fun a => U.r ω*a) he]
  · linarith only [mul_le_mul_of_nonneg_left hb hu.1.le,
      congrArg (fun a => V.r ω*a) hp.2]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem bounded {U V : LD.Profile μ} {d : ℝ} {f : (E →L[ℝ] ℝ) → E → ℝ}
    (h : Perturb U V A d f) (hd : 0<d)
    (hu : 0<U.r ω ∧ U.r ω • ω.1 ∈ U.body ∧ U.r ω • ω.1 ∉ interior U.body)
    (hv : 0<V.r ω ∧ V.r ω • ω.1 ∈ V.body ∧ V.r ω • ω.1 ∉ interior V.body) :
    |(V.r ω-U.r ω)/d| ≤ U.r ω*A := by
  obtain ⟨p,hp⟩ := contact_exists U hu
  obtain ⟨q,hq,he⟩ := h.active _ hv.2.1 hv.2.2
  obtain ⟨hl,hr⟩ := slopes h hd ⟨hu.1,hu.2.1⟩ ⟨hv.1,hv.2.1⟩ hp hq he
  rw [abs_le,← mul_neg]
  exact ⟨(mul_le_mul_of_nonneg_left (abs_le.mp (h.bound _ hv.2.1 _ hq)).1 hu.1.le).trans hl,
    hr.trans (mul_le_mul_of_nonneg_left (abs_le.mp (h.bound _ hv.2.1 _ hp.1)).2 hu.1.le)⟩

end Planar.LY
