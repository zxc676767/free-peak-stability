import BPBase
import BLModel

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

def infoLaw (f : Space n → ℝ) := (sampling f).map (information f)

theorem weighted_finite (h : Law s f) (a : ℝ) :
    Ref.weighted (infoLaw f) (Iic a) < ⊤ := by
  rw [infoLaw,h.weighted_info]
  exact ENNReal.ofReal_lt_top

theorem at_zero (h : Law s f) : Tendsto
    (fun i : ℕ => Ref.weighted (infoLaw f) (Iic (1/((i:ℝ)+1)))) atTop
    (𝓝 (Ref.weighted (infoLaw f) (Iic 0))) := by
  let J := fun i : ℕ => Iic (1/((i:ℝ)+1))
  have he : (⋂ i, J i) = Iic (0:ℝ) := by
    ext t
    simp only [J,mem_iInter,mem_Iic]
    constructor
    · intro hh
      by_contra! ht
      obtain ⟨i,hi⟩ := exists_nat_one_div_lt ht
      exact not_le.mpr hi (hh i)
    exact fun ht _ => ht.trans (by positivity)
  rw [← he]
  have ha : Antitone J := by
    intro i j hij
    apply Iic_subset_Iic.mpr
    gcongr
  exact tendsto_measure_iInter_atTop (fun _ => nullMeasurableSet_Iic) ha
    ⟨0,(weighted_finite h _).ne⟩

theorem same_law (hf : Law s f) (hg : Law s g) :
    Same f g ↔ infoLaw f = infoLaw g := by
  constructor
  · intro he
    have h1 (t : ℝ) (ht : 0 < t) : Ref.weighted (infoLaw f) (Iic t) =
        Ref.weighted (infoLaw g) (Iic t) := by
      rw [infoLaw,infoLaw,hf.weighted_info,hg.weighted_info,tilt_info hf,tilt_info hg,he t ht]
    have h (t : ℝ) : Ref.weighted (infoLaw f) (Iic t) =
        Ref.weighted (infoLaw g) (Iic t) := by
      rcases lt_trichotomy t 0 with ht|rfl|ht
      · rw [infoLaw,infoLaw,hf.weighted_info,hg.weighted_info,
          (mul_eq_zero.mp (p_zero (info_nn hf) ht)).resolve_left (Real.exp_pos _).ne',
          (mul_eq_zero.mp (p_zero (info_nn hg) ht)).resolve_left (Real.exp_pos _).ne']
      · exact tendsto_nhds_unique ((at_zero hf).congr (fun i => h1 _ (by positivity))) (at_zero hg)
      exact h1 t ht
    letI : IsLocallyFiniteMeasure (Ref.weighted (infoLaw f)) :=
      ⟨fun x => ⟨Iic (x+1),Iic_mem_nhds (by linarith),weighted_finite hf _⟩⟩
    have hh : Ref.weighted (infoLaw f) = Ref.weighted (infoLaw g) := by
      apply Measure.ext_of_Ioc
      intro a b hab
      rw [← Iic_diff_Iic,measure_diff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic
        (weighted_finite hf a).ne, measure_diff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic
        (weighted_finite hg a).ne,h a,h b]
    rw [← cancel_weighted (infoLaw f),hh,cancel_weighted]
  intro he t ht
  have hh := congrArg (fun μ => Ref.weighted μ (Iic t)) he
  dsimp only [infoLaw] at hh
  rw [hf.weighted_info,hg.weighted_info,tilt_info hf,tilt_info hg] at hh
  exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hf.M_eq.1.le measureReal_nonneg)
    (mul_nonneg hg.M_eq.1.le measureReal_nonneg)).mp hh

end Planar.BL
