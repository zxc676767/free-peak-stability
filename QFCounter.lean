import QFTune
import QFSupport

/-! For each 0 < β < 1, every positive dimension admits an actual
log-concave density with prescribed peak and varentropy βn. The
standardized information has a dimension-independent upper endpoint. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QC
open ND Dimension
variable {n : ℕ} {f : Space n → ℝ}

open QF

theorem finite_counterexample {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 1) :
    ∃ B c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ m : ℝ, 0 < m →
      ∃ f : Space n → ℝ, Law 0 f ∧ M f = m ∧ BL.variance f = β*n ∧
        (∀ᵐ x ∂sampling f, standardized f x ≤ B) ∧ cdf f B = 1 ∧ c ≤ kol f := by
  obtain ⟨r,hr,hr'⟩ := factor hβ
  let B := (r+1)/Real.sqrt β
  refine ⟨B,1-Phi B,sub_pos.mpr (Phi_lt B),?_⟩
  intro n hn m hm
  obtain ⟨a,ha,hv,hw⟩ := tuned hn hβ hr hr'
  have ha' := hβ.1.trans_le ha.1
  obtain ⟨f,hf,hM,hp,hmean,hvar⟩ :=
    BL.realize hn (s:=0) (by simp) hm (BP.low_arc 0 ha')
  have ev := hvar.trans hv
  have hb : ∀ᵐ x ∂sampling f, standardized f x ≤ B :=
    standardize_upper hn hβ.1 ev (supported hf hn ha' hp) (by rw [hmean];exact hw)
  have hc := cdf_one hf hb
  refine ⟨f,hf,hM,ev,hb,hc,?_⟩
  exact le_trans (by rw [hc];exact le_abs_self _) (kol_ge hf B)

end Planar.QC

