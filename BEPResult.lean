import BEPRecovery
import BEPUniform
import BEPSaddle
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

variable {m : ℕ} {X : Set (Space (m+2))} {z : Space (m+2)} {f : Dir (m+2) → ℝ}
    {E : ℝ} {P A' B' H J T : ℕ → Set (Space (m+2))} {δ : ℕ → ℝ}

/-- Both price limits use a single scalar and the given recovery sequence.
The second estimate is simultaneous over all bounded-diameter test bodies. -/
theorem pair (hs : 0<1+((m+2:ℕ):ℝ)*s) (hk : PR.Solid X) (hi : 0∈interior X)
    (hf : MemLp f 2 (σ (m+2))) (h : BDN.Marked X z 2 f E P A' B') :
    ∃ c∈Ioo (-1:ℝ) 1, BEO.value s c X f (ICW.contact X z)=IGM.peak s X f z ∧
      Tendsto (fun j => BEO.value s c (P j) (BEO.speed (P j) (A' j) (B' j))
        (BDN.artificial (P j) z (OQ.shrink j))) atTop (𝓝 (IGM.peak s X f z)) ∧
      ∀ R : ℝ, ∀ e>0, ∀ᶠ j in atTop, ∀ Y : Set (Space (m+2)), PR.Solid Y →
        Metric.diam Y ≤ R → |difference s c (P j) z (OQ.shrink j) Y| < e := by
  obtain ⟨c,hc,he⟩ := fixed_price (by omega) hs hk hi (hf.integrable (by norm_num)) z
  refine ⟨c,hc,he,?_,fun R _ h' => uniform (by omega) hs hc hk hi h.coupled R h'⟩
  rw [←he]
  exact recovery hs hc hk hi hf h

/-- Direct marked recovery from an aligned trace. -/
theorem aligned (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : OP.Aligned X H J T δ f) (hz : z∈X) :
    ∃ P A B, BDN.Marked X z 2 f (OR.relaxed X f) P A B ∧
      ∃ c∈Ioo (-1:ℝ) 1, BEO.value s c X f (ICW.contact X z)=IGM.peak s X f z ∧
      Tendsto (fun j => BEO.value s c (P j) (BEO.speed (P j) (A j) (B j))
        (BDN.artificial (P j) z (OQ.shrink j))) atTop (𝓝 (IGM.peak s X f z)) ∧
      ∀ R : ℝ, ∀ e>0, ∀ᶠ j in atTop, ∀ Y : Set (Space (m+2)), PR.Solid Y →
        Metric.diam Y ≤ R → |difference s c (P j) z (OQ.shrink j) Y| < e := by
  obtain ⟨P,A,B,hm⟩ := BDN.aligned h hz
  exact ⟨P,A,B,hm,pair hs h.body h.center h.square hm⟩

end Planar.BEP
