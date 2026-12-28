import QFCounter
import QSThreshold

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QC

variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


open ND Dimension
theorem explicit_threshold (hn : 0 < n) {f : Space n → ℝ} (hf : Law 0 f)
    (hv : 0 < BL.variance f) :
    kol f ≤ (7+9/Real.sqrt (2*Real.pi)) *
    (1/Real.sqrt (n:ℝ)+(1-BL.variance f/n)^((1:ℝ)/3)) := by
  have he : 7+9/Real.sqrt (2*Real.pi) = QG.constant + 1/TG.K + 1 + (2+2/TG.K) := by
    rw [QG.constant,TG.K_eq]
    ring
  rw [he]
  exact kol_le hf (QS.optimized hn hf hv)

theorem no_universal_rate (hβ : β ∈ Ioo (0:ℝ) 1)
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℝ, 0 < m →
      ∃ f : Space n → ℝ, Law 0 f ∧ M f = m ∧ BL.variance f = β*n ∧ d n < kol f := by
  obtain ⟨_,_,hc,h⟩ := finite_counterexample hβ
  filter_upwards [eventually_gt_atTop 0,hd.eventually (gt_mem_nhds hc)] with n hn he
  intro m hm
  obtain ⟨f,hf,hM,hv,_,_,hk⟩ := h n hn m hm
  exact ⟨f,hf,hM,hv,he.trans_le hk⟩

theorem refute_eight (hβ : β ∈ Ioo (0:ℝ) 1) :
    ¬ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ f : Space n → ℝ, Law 0 f →
       BL.variance f = β*n → kol f ≤ C/Real.sqrt (n:ℝ) := by
  rintro ⟨C,hC⟩
  have hd := (QS.sqrt_top.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop C
  obtain ⟨n,hn,he⟩ := (hC.and (no_universal_rate hβ hd)).exists
  obtain ⟨f,hf,_,hv,hk⟩ := he 1 one_pos
  exact not_lt_of_ge (hn f hf hv) hk

end Planar.QC
