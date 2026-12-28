import BEOResult
import IGMPeak
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEP
open Dimension NP NJ OP OQ BEO
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}
variable {ε : ℕ → ℝ}

theorem value_le_peak (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hk : PR.Solid K) (hi : 0∈interior K) (hf : Integrable F (σ n)) (p : Space n) :
    BEO.value s c K F (ICW.contact K p) ≤ IGM.peak s K F p := by
  refine le_csInf ⟨_,0,0,rfl⟩ ?_
  rintro _ ⟨b,x,rfl⟩
  refine (value_le hn hs hc K F (ICW.contact K p) b x).trans ?_
  rw [contact_payoff hk hi hf]
  exact IDE.le_score hn hs (YJ.plus_nn _ _) (YJ.minus_nn _ _) (YJ.minus_nn _ _) (YJ.flip hc)

theorem peak_le (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hk : PR.Solid K) (hi : 0∈interior K) (hf : Integrable F (σ n))
    (h : ∀ c∈Ioo (-1:ℝ) 1, fit s c K F (ICW.contact K p) b x ≤ L) :
    IGM.peak s K F p ≤ L := by
  have h₀ : (0:ℝ)∈Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero,one_pos⟩
  refine le_trans (b:=IGM.fit s K F (ICW.supportMask K p) b x)
    (csInf_le ⟨0,?_⟩ ⟨b,x,rfl⟩) ?_
  · rintro _ ⟨d,y,rfl⟩
    refine (fit_nonneg hn hs h₀ K F (ICW.contact K p) d y).trans ?_
    rw [contact_payoff hk hi hf]
    exact IDE.le_score hn hs (YJ.plus_nn _ _) (YJ.minus_nn _ _) (YJ.minus_nn _ _) (YJ.flip h₀)
  rw [IGM.fit,IDE.value,IDE.score]
  refine csSup_le ⟨_,0,h₀,rfl⟩ ?_
  rintro _ ⟨c,hc,rfl⟩
  have hh := h (-c) (YJ.flip hc)
  rw [contact_payoff hk hi hf,neg_neg] at hh
  exact hh

end Planar.BEP
