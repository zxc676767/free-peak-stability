import BPBase
import BLPattern
import BLModel
import BPArc

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

/-- All conclusions are on the sampling spaces of the two original densities. -/
structure Comparison (f g : Space n → ℝ) (P : Prop) : Prop where
  original : Sharp (sampling f) (information f) (sampling g) (information g) P
  lifted : Sharp ((sampling f).prod noise) (Z (information f))
    ((sampling g).prod noise) (Z (information g)) P
  le : variance f ≤ variance g
  eq : variance f = variance g ↔ P

theorem compare (hf : Law s f) (hg : Law s g) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (he : mean f = mean g) (ha : Arc s F) (hb : Arc s G)
    (hF : ∀ t > 0, tilt (sampling f) (information f) t = F t ^ n)
    (hG : ∀ t > 0, tilt (sampling g) (information g) t = G t ^ n)
    (hx : Cross F G) (hP : Same f g ↔ P) : Comparison f g P := by
  letI := hf.sampling_prob
  letI := hg.sampling_prob
  obtain ⟨hi,h₂,_⟩ := hf.moments hn hs
  obtain ⟨hj,h₃,_⟩ := hg.moments hn hs
  have hd : diff n F G =ᵐ[volume] (fun t => p (sampling g) (information g) t -
      p (sampling f) (information f) t) := by
    filter_upwards [ae_ne_real 0] with t ht
    rcases lt_or_gt_of_ne ht with e|e
    · rw [diff,if_neg (not_lt.mpr e.le),p_zero (info_nn hf) e,p_zero (info_nn hg) e,sub_zero]
    simp only [p,hF t e,hG t e,diff,if_pos e,mul_sub]
  have hq : diff n F G =ᵐ[volume] 0 ↔ P := by
    rw [diff_zero ha hb,← hP,Same]
    exact forall_congr' fun t => forall_congr' fun ht => by
      rw [← hF t ht,← hG t ht,tilt_info hf,tilt_info hg]
  obtain ⟨a,b,hp⟩ := pattern hn ha hb hx
    ((balanced (info_meas hf) (info_meas hg) hi hj he).replace hd)
  obtain ⟨ho,hz⟩ := remove_noise (info_meas hf) (info_meas hg) hi hj he hd hp
  rw [← hq]
  refine ⟨ho,hz,?_,?_⟩
  · unfold variance mean
    rw [var_eq hi h₂,var_eq hj h₃]
    exact sub_le_sub (ho.weak _ square_strict.convexOn h₂ h₃)
      (congrArg (fun r : ℝ => r^2) he).symm.le
  · unfold variance mean
    unfold mean at he
    rw [var_eq hi h₂,var_eq hj h₃,he,sub_left_inj]
    exact ho.equal _ square_strict h₂ h₃

theorem lower (hl : Law s l) (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (ha : 0 < a) (hp : ProfileOf l (BP.low s a)) (he : mean l = mean f) :
    Comparison l f (ProfileOf f (BP.low s a)) := by
  obtain ⟨k,hk,ht⟩ := profile_scale hl hn hs (low_arc s ha) hp
  obtain ⟨G,hg,hu⟩ := info_arc hf hn
  apply compare hl hf hn hs he ((low_arc s ha).mul hk) hg ht hu (lower_cross hg a k)
  rw [← same_profile hp]
  exact forall_congr' fun _ => forall_congr' fun _ => eq_comm

theorem upper (hf : Law s f) (hu : Law s u) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hc : 0 < c) (hp : ProfileOf u (high s c)) (he : mean f = mean u) :
    Comparison f u (ProfileOf f (high s c)) := by
  obtain ⟨k,hk,ht⟩ := profile_scale hu hn hs (high_arc s hc.le) hp
  obtain ⟨F,hg,hv⟩ := info_arc hf hn
  exact compare hf hu hn hs he hg ((high_arc s hc.le).mul hk) hv ht
    (upper_cross hg c k) (same_profile hp)

end Planar.BL
