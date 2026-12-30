import Z9Rank
import Z9Push
import Z9Marginal
import Z9SPairing
import Z9TSplits
import Z9MSup
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology Classical
namespace Planar.Z9
open Z9S Z8L ND Dimension
set_option maxHeartbeats 1400000
variable {D P Q : Measure ℝ} {p q h k X : ℝ → ℝ} {a b m w t x y : ℝ}

open JA
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1
variable {Y W r : ℝ → ℝ} {S : Set ℝ}

variable {n : ℕ} {f : Space n → ℝ}
def score (p q : ℝ → ℝ) (w : ℝ) (r : ℝ → ℝ) (u : ℝ) :=
  regular p (zed p q w) (r u)
def delta (X p q : ℝ → ℝ) (w : ℝ) (r : ℝ → ℝ) (u : ℝ) :=
  regular p (ell X p q w) (r u)
def splitZ (p q : ℝ → ℝ) (w : ℝ) (r : ℝ → ℝ) (t : ℝ) :=
  -(∫ u in Iic t, score p q w r u ∂unitM)

def Good (p r : ℝ → ℝ) := {u | u ∈ I ∧ 0 < p (r u)}
theorem good_ae (hp : Measurable p) (hr : MeasurePreserving r unitM (wt D p)) :
    ∀ᵐ u ∂unitM, u ∈ Good p r := by
  have ht := hr.quasiMeasurePreserving.ae (wt_ae hp)
  exact (show ∀ᵐ u ∂unitM, u ∈ I from ae_restrict_mem measurableSet_Ioo).and ht

theorem good_mono (h : OrderedRatio p k) (hm : MonotoneOn r I) :
    MonotoneOn (fun u => regular p k (r u)) (Good p r) := by
  intro u hu v hv huv
  exact ratio_mono h hu.2 hv.2 (hm hu.1 hv.1 huv)

namespace Frame
variable (H : Frame D X p q w b) (hr : MeasurePreserving r unitM (wt D p))
include H hr

theorem diff (h : Z9T.Rank (fun u => X (r u))) (t : ℝ) :
    splitZ p q w r t - Z9T.tail (fun u => X (r u)) t =
      -(∫ u in Iic t, delta X p q w r u ∂unitM) := by
  have he : delta X p q w r =ᵐ[unitM] fun u => score p q w r u - X (r u) := by
    filter_upwards [good_ae H.pm hr] with u hu
    unfold delta score regular ell
    rw [sub_div,mul_div_cancel_right₀ _ hu.2.ne']
  have hi : Integrable (score p q w r) unitM := (trend_regular H.ztrend H.pm hr).1
  rw [integral_congr_ae (ae_restrict_of_ae he),integral_sub hi.integrableOn h.int.integrableOn,
    h.low,splitZ]
  ring

theorem total_z (hm : MonotoneOn r I) :
    mass D (zed p q w) = ⨆ t : I, splitZ p q w r t := by
  rw [← neg_mass H.ztrend H.pm hr]
  exact Z9M.sup_negative (trend_regular H.ztrend H.pm hr).1
    ⟨Good p r,good_ae H.pm hr,good_mono H.zord hm⟩

theorem singular_support :
    ∀ᵐ u ∂unitM, X (r u) * (∫ y, outside p (ell X p q w) y ∂D) ≤
      ∫ y, X y*outside p (ell X p q w) y ∂D :=
  (good_ae H.pm hr).mono fun _ hu => out_bound H.ltrend H.pm hu.2
end Frame

theorem actual_pair (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (hb : b = BL.variance f/n) (hw : w = 1/Real.sqrt n)
    (H : Frame Z9R.base (shift f w) p q w b)
    (hp : Z9R.original f = wt Z9R.base p)
    (hq : Z8F.law f = wt Z9R.base q) :
    ∃ Q ν ρ, Pairing f b w (mass Z9R.base (zed p q w)) Q ν ρ := by
  have hm := H.marginals
  rw [← hp,← hq] at hm
  have ep : Z9S.law f b = (Z9R.original f).map (shift f w) := push_law hf hv hb hw
  have eq : smooth (Z9S.law f b) w = (Z8F.law f).map (shift f w) := push_smooth hf hv hb hw
  rw [← ep,← eq] at hm
  exact ⟨_,_,_,hm.pairing hn hf hv (by rw [hb];positivity) H.hw⟩
end Planar.Z9
