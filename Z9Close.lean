import Z8KCertificate
import Z9Tail
import Z9TSingular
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

theorem Frame.last_split (H : Frame D X p q w b) (hr : MeasurePreserving r unitM (wt D p))
    (hm : MonotoneOn r I) (hx : Z9T.Rank (fun u => X (r u))) (ht : t ∈ I) :
    (splitZ p q w r t - Z9T.tail (fun u => X (r u)) t) *
      Z9T.tail (fun u => X (r u)) t ≤ t*(1-t)*(1-b) := by
  obtain ⟨iw,hw⟩ := trend_regular H.ltrend H.pm hr
  obtain ⟨ixw,he⟩ := regular_moment H.pm H.pn H.ltrend.ms H.mono.measurable H.ltrend.ixk hr
  rw [H.lx] at he
  rw [H.diff hr hx t]
  exact Z9T.singular hx (good_mono H.det hm) (good_ae H.pm hr) iw ixw hw he
    (H.singular_support hr) ht

/-- Genuine couplings, lifted law and split functions. No regularity beyond Law 0 f. -/
theorem pair_data : Z8L.PairData := by
  intro n hn f hf b w hb hw hu _ _
  have hn' : 0 < n := by omega
  have hv : 0 < BL.variance f := by
    have h : 0 < BL.variance f / n := by rw [← hb];linarith
    exact (div_pos_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mp h
  obtain ⟨p,q,H,hp,hq⟩ := frame_exists hn' hf hv hb hw
  letI := hf.sampling_prob
  letI : IsProbabilityMeasure (Z9R.original f) :=
    isProbabilityMeasure_map (CX.info_meas hf).aemeasurable
  let r := quantile (Z9R.original f)
  have hr : MeasurePreserving r unitM (wt Z9R.base p) := by
    rw [← hp]
    exact quantile_mp _
  have hm : MonotoneOn r I := Z7.qmono _
  have hx : Z9T.Rank (fun u => shift f w (r u)) := (Z9T.Y_rank hn' hf hv hb hw).1
  obtain ⟨Q,ν,ρ,hρ⟩ := actual_pair hn' hf hv hb hw H hp hq
  refine ⟨_,_,_,splitZ p q w r,Q,ν,ρ,H.mpos.le,Z9T.splits hn hf hv hb hw
    (H.total_z hr hm) ?_,hρ⟩
  exact fun _ ht => H.last_split hr hm hx ht

theorem gap : Z8C.AboveGap := pair_data.stein.gap
end Planar.Z9

#print axioms Planar.Z9.pair_data
#print axioms Planar.Z9.gap
