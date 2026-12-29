import Z7PBase
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7P
open QP
variable {m k : ℕ} {c γ d a u v x y : ℝ}


def score (b : Vec k) (z : Vec k) := ∑ i, JA.score (b i) (z i)

theorem score_mp (b : Vec k) (hb : ∀ i, 0 < b i) :
    MeasurePreserving (score b) (raw k) (JA.center (∑ i, b i)) := by
  induction k with
  | zero =>
    have hz : score b = fun _ => 0 := by funext z;simp [score]
    rw [hz,Finset.univ_eq_empty,Finset.sum_empty,JA.center_zero]
    exact ⟨measurable_const,by rw [Measure.map_const,measure_univ,one_smul]⟩
  | succ k ih =>
    let b' := fun i : Fin k => b i.succ
    have hb' (i : Fin k) : 0 < b' i := hb _
    have hs := ((JA.score_mp (hb 0)).prod (ih b' hb')).comp (chart_hd k).source
    have hh := (JA.center_add (hb 0).le (Finset.sum_nonneg (s:=Finset.univ)
      (fun i _ => (hb' i).le))).comp hs
    have he : score b = (fun z : ℝ × ℝ => z.1 + z.2) ∘
        (Prod.map (JA.score (b 0)) (score b') ∘ hd k) := by
      funext z
      rw [Function.comp_apply,Function.comp_apply,hd_apply,score,Fin.sum_univ_succ]
      rfl
    rw [he,Fin.sum_univ_succ]
    exact hh

theorem take_pos {b : Vec k} (hb : ∀ i, 0 < b i) :
    ∀ᵐ z ∂raw k, ∀ i, 0 < JA.take (b i) (z i) :=
  ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae
    (μ:=fun _ : Fin k => CX.noise) (i:=i)).eventually
      ((JA.take_mp (hb i)).quasiMeasurePreserving.ae (JA.law_positive (hb i)))

theorem score_mom {b : Vec k} (hb : ∀ i, 0 < b i) :
    Moments (raw k) (score b) (∑ i, b i) (2*∑ i, b i) :=
  (JA.center_moments (Finset.sum_nonneg fun i _ => (hb i).le)).pull (score_mp b hb)

end Planar.Z7P
