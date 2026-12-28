import OKQuant
import OKLimit

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {A : ℝ → Set ℝ} {F : ℝ → ℝ} {v w p : ℝ}

theorem ordinary (hs : 0<1+2*s) (hf : FG.QuantileData (ν s) (Z s) A F)
    (hc : c ∈ Ioo (-1:ℝ) 1) (hh : cutoff (ν s) (Z s) ≤ (1+c)/2) :
    ∃ p, p ∈ Icc (0:ℝ) 1 ∧
      (∫ t, |1-p*Z s t| ∂ν s) = F c + c*(1-p) := by
  letI := ν_prob hs
  obtain ⟨v,hv,he⟩ := split_hi hf hc (Z_meas s) ((Z_pos hs).mono fun _ h => h.le)
    (Z_atomless hs 1) hh
  have hv' := zero_lt_one.trans_le hv
  refine ⟨1/v,⟨by positivity,(div_le_one hv').mpr hv⟩,?_⟩
  have hi : Integrable (fun t => 1-1/v*Z s t) (ν s) :=
    (integrable_const _).sub (hf.int.const_mul _)
  have ha : (∫ t, |1-1/v*Z s t| - c*(1-1/v*Z s t) ∂ν s) = F c := by
    rw [← mul_one (F c), ← tilt_affine hf (Ioo_subset_Icc_self hc) 1 (1/v)]
    apply integral_congr_ae
    filter_upwards [he] with t ht
    rw [one_div,inv_mul_eq_div]
    by_cases h : t∈A c
    · rw [tilt_on h,abs_of_pos (sub_pos.mpr ((div_lt_one hv').mpr (ht.1 h)))]
      ring
    rw [tilt_off h,abs_of_neg (sub_neg.mpr ((one_lt_div hv').mpr (ht.2 h)))]
    ring
  rw [integral_sub hi.abs (hi.const_mul _),integral_const_mul,
    integral_sub (integrable_const _) (hf.int.const_mul _),integral_const_mul,Z_mass hs] at ha
  simp [Measure.real] at ha ⊢
  linarith only [ha]

theorem pick_weight (hu : 0<u) (hp : p≤1) (hm : m≤1) :
    ∃ a, a∈Icc (0:ℝ) 1 ∧ (1-a)*(1-p) = u*a*(1-m) := by
  let f := fun a : ℝ => u*a*(1-m) - (1-a)*(1-p)
  have h0 : f 0 ≤ 0 := by simp [f,hp]
  have h1 : 0 ≤ f 1 := by simpa [f] using mul_nonneg hu.le (sub_nonneg.mpr hm)
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc zero_le_one (show Continuous f by
    unfold f;fun_prop).continuousOn (show (0:ℝ) ∈ Icc (f 0) (f 1) from ⟨h0,h1⟩)
  exact ⟨a,ha,(sub_eq_zero.mp he).symm⟩

theorem mix_price (hs : 0<1+2*s) (ha : a∈Icc (0:ℝ) 1)
    (heq : (1-a)*(1-p) = u*a*(1-m))
    (hp : p∈Icc (0:ℝ) 1) (hm : m∈Icc (0:ℝ) 1)
    (ep : (∫ t, |1-p*Z s t| ∂ν s) = F c + c*(1-p))
    (em : (∫ t, |1-m*Z s t| ∂ν s) = F (-c) + (-c)*(1-m)) :
    ∃ b d, b≤d ∧ Balance s u a b d ∧ price s u a b d = (1-a)*F c + a*(u*F (-c)) := by
  letI := ν_prob hs
  let r := (1+2*s)/2
  have hr : 0<r := by unfold r;positivity
  have hp' := hp.1
  have hm' := hm.1
  have ha' := ha.1
  have ha'' := sub_nonneg.mpr ha.2
  refine ⟨-(a*m*r),(1-a)*p*r,le_trans (neg_nonpos.mpr (by positivity)) (by positivity),?_,?_⟩
  · have h := Z_mass hs
    unfold Z at h
    rw [integral_const_mul,ν_integral,pdf_T_mass] at h
    unfold Balance lin
    rw [show u * -(a*m*r)+(1-a)*p*r = ((1-a)*p-u*a*m)*r by ring,mul_assoc]
    change r*(FG.J 2 s 0 / FG.J 1 s 0) = 1 at h
    rw [h]
    linarith only [heq]
  have hcost (t : ℝ) : cost u a (-(a*m*r)) ((1-a)*p*r) (T s t) =
      u*a*|1-m*Z s t| + (1-a)*|1-p*Z s t| := by
    rw [cost,show a + -(a*m*r)*T s t = a*(1-m*Z s t) by unfold Z r;ring,
      show 1-(a+(1-a)*p*r*T s t) = (1-a)*(1-p*Z s t) by unfold Z r;ring,
      abs_mul,abs_mul,abs_of_nonneg ha',abs_of_nonneg ha'']
    ring
  have hi (z : ℝ) : Integrable (fun t => |1-z*Z s t|) (ν s) :=
    ((integrable_const _).sub ((Z_int hs).const_mul z)).abs
  unfold price
  simp_rw [hcost]
  rw [integral_add ((hi m).const_mul _) ((hi p).const_mul _),integral_const_mul,
    integral_const_mul,ep,em]
  linarith only [congrArg (· * c) heq]

theorem combine (hs : 0<1+2*s) (hu : 0<u) (he : u*F (-c)=F c)
    (hp : p∈Icc (0:ℝ) 1) (hm : m∈Icc (0:ℝ) 1)
    (ep : (∫ t, |1-p*Z s t| ∂ν s) = F c + c*(1-p))
    (em : (∫ t, |1-m*Z s t| ∂ν s) = F (-c) + (-c)*(1-m)) :
    ∃ a b d, a∈Icc (0:ℝ) 1 ∧ b≤d ∧ Balance s u a b d ∧ price s u a b d = F c := by
  obtain ⟨a,ha,heq⟩ := pick_weight hu hp.2 hm.2
  obtain ⟨b,d,hb,h₀,h₁⟩ := mix_price hs ha heq hp hm ep em
  exact ⟨a,b,d,ha,hb,h₀,h₁.trans (by rw [he];ring)⟩
end Planar.OK
