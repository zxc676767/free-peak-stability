import Z8CRank
import Z8BReverse
import Z8BOptimum
import Z8AMean
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8C
open ND Dimension JA
set_option maxHeartbeats 1200000
variable {n : ℕ} {f : Space n → ℝ} {a t C : ℝ}
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1
variable {X B : ℝ → ℝ} {u v p m b : ℝ}

def point (f : Space n → ℝ) (t : ℝ) := QC.cdf f t - QC.Phi t
def edge (a : ℝ) := -(M a / Real.sqrt (V a))

theorem edge_identity (ha : 0 < a) :
    Z8B.score a = Real.exp (-a) - QC.Phi (edge a) := by
  rw [← test_zero ha, test, edge,zero_sub,zero_sub,mul_neg_one,neg_div]

theorem cdf_lt (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f) (ht : t < 0) :
    QC.cdf f t < 1 := by
  by_contra! h
  obtain ⟨hi,_,he,_⟩ := qmom hn hf hv t
  have hx : ∀ᵐ u ∂unitM, Xq f t u ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact sub_nonpos.mpr ((Z8A.qle hf hu _).mpr (hu.2.le.trans h))
  have hz := integral_nonpos_of_ae hx
  linarith only [he,hz,ht]

theorem point_control (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (hh : 1/2 < point f t) :
    ∃ b : ℝ, 0 < b ∧ t < 0 ∧ Real.exp (-b) = QC.cdf f t ∧ edge b ≤ t ∧
      point f t ≤ Z8B.score b ∧
      (∫ u,(M b * Xq f t u - (-t) * cap b u)^2 ∂unitM) ≤ M b^2 - (-t)^2*V b := by
  unfold point at hh
  have hp : 0 < QC.cdf f t := by linarith only [hh,(QC.Phi_bounds t).1]
  have ht : t < 0 := by
    by_contra! h
    have hh' := QS.Phi_inc.monotone h
    rw [JH.Phi_zero] at hh'
    linarith only [hh,(QC.cdf_bounds hf t).2,hh']
  let b := -Real.log (QC.cdf f t)
  have hb : 0 < b := neg_pos.mpr (Real.log_neg hp (cdf_lt hn hf hv ht))
  have he : Real.exp (-b) = QC.cdf f t := by rw [show -b = _ from neg_neg _,Real.exp_log hp]
  have hr := ordered_q hf hv hb he.le
  obtain ⟨ix,ix₂,hx,hs⟩ := qmom hn hf hv t
  have ht' : edge b ≤ t := neg_le.mp (hr.bound hb ix ix₂ hx hs (neg_nonneg.mpr ht.le))
  refine ⟨b,hb,ht,he,ht',?_,hr.gap hb ix ix₂ hx hs (neg_nonneg.mpr ht.le)⟩
  rw [point,edge_identity hb,he]
  exact sub_le_sub_left (QS.Phi_inc.monotone ht') _

theorem point_bound (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a) (t : ℝ) :
    point f t ≤ Z8B.score a := by
  by_cases h : 1/2 < point f t
  · obtain ⟨b,hb,_,_,_,hs,_⟩ := point_control hn hf hv h
    exact hs.trans (hm hb)
  linarith only [h,(Z8B.at_max ha hm).2.2]

theorem uniform_kol (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a) :
    QC.kol f ≤ Z8B.score a := by
  apply QC.kol_le hf
  intro t
  refine abs_le.mpr ⟨?_,point_bound hn hf hv ha hm t⟩
  have h := Z8B.reverse hn hf hv (Z8A.mean_lower hn hf hv) t
  linarith only [h,(Z8B.at_max ha hm).2.2]

end Planar.Z8C