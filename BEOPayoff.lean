import BEOInt
import IDEMask
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEO
open Dimension NP NJ OP OQ
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}

theorem payoff (hf : Integrable F (σ n)) (hC : MeasurableSet C) (s c : ℝ) :
    (∫ ω, fee n s c (ω∈C) (F ω) ∂σ n) =
      IDE.payoff n s (-c) (YJ.plus (σ n) F) (YJ.minus ((σ n).restrict Cᶜ) F)
        (IDE.contactMass (σ n) C F) := by
  have hi : Integrable (fun ω => max (F ω) 0*YH.price n s (-c)) (σ n) :=
    hf.pos_part.mul_const _
  have hq : Integrable (fun ω => max (-F ω) 0*YH.price n s c) (σ n) :=
    hf.neg.pos_part.mul_const _
  have hz : Integrable (fun ω => max (-F ω) 0*ICZ.priceStar n s c) (σ n) :=
    hf.neg.pos_part.mul_const _
  have hh (ω) : fee n s c (ω∈C) (F ω) =
      max (F ω) 0*YH.price n s (-c)+
      Cᶜ.indicator (fun w => max (-F w) 0*YH.price n s c) ω+
      C.indicator (fun w => max (-F w) 0*ICZ.priceStar n s c) ω := by
    by_cases h : ω∈C <;> simp [fee,h,BBX.contact,BBX.ordinary]
  simp_rw [hh]
  have hi' : Integrable (fun ω => max (F ω) 0*YH.price n s (-c)+
      Cᶜ.indicator (fun w => max (-F w) 0*YH.price n s c) ω) (σ n) :=
    hi.add (hq.indicator hC.compl)
  rw [integral_add hi' (hz.indicator hC),
    integral_add hi (hq.indicator hC.compl),integral_indicator hC,integral_indicator hC.compl,
    integral_mul_const,integral_mul_const,integral_mul_const,IDE.payoff,neg_neg]
  rfl

theorem contact_payoff (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : Integrable F (σ n)) (s c b : ℝ) (x p : Space n) :
    fit s c K F (ICW.contact K p) b x =
      IDE.payoff n s (-c) (YJ.posMass K F b x)
        (YJ.minus ((σ n).restrict (ICW.supportMask K p)ᶜ) (YJ.residual K F b x))
        (IDE.contactMass (σ n) (ICW.supportMask K p) (YJ.residual K F b x)) := by
  rw [YJ.posMass,←payoff (residual_int hk hi hf b x) (ICW.mask_compact hi hk p).measurableSet]
  apply integral_congr_ae
  filter_upwards [ICW.mask_ae hk hi] with ω hω
  rw [hω p]

end Planar.BEO
