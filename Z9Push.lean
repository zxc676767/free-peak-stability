import Z9Frame
import Z9SScale
import Z9RPair
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology Classical
namespace Planar.Z9
open Z9S Z8L ND Dimension
set_option maxHeartbeats 1400000
variable {D P Q : Measure ℝ} {p q h k X : ℝ → ℝ} {a b m w t x y : ℝ}


variable {n : ℕ} {f : Space n → ℝ}
def shift (f : Space n → ℝ) (w x : ℝ) := w * (x - BL.mean f)

theorem normal (hp : Measurable p) (hn : ∀ x, 0 ≤ p x)
    (e : P = wt D p) [IsProbabilityMeasure P] :
    Integrable p D ∧ (∫ x, p x ∂D) = 1 := by
  subst P
  constructor
  · simpa using ((wt_iff (D:=D) hp hn).mp (integrable_const (1:ℝ)))
  rw [← wt_mass hp hn,measureReal_univ_eq_one]

theorem map_moment (hp : Measurable p) (hn : ∀ x, 0 ≤ p x)
    (hx : Measurable X) (e : P = (wt D p).map X)
    (hh : Measurable h) (hi : Integrable h P) (he : (∫ x, h x ∂P) = a) :
    Integrable (fun x => h (X x)*p x) D ∧ (∫ x, h (X x)*p x ∂D) = a := by
  subst P
  rw [integrable_map_measure hh.aestronglyMeasurable hx.aemeasurable,wt_iff hp hn] at hi
  rw [integral_map hx.aemeasurable hh.aestronglyMeasurable,wt_int hp hn] at he
  exact ⟨hi,he⟩

theorem det_of_order (hn : 0 < n) (hw : w = 1/Real.sqrt n)
    (h : ∀ s t : ℝ, s ≤ t → (t-s)*p s*p t ≤ (n:ℝ)*(p s*q t-p t*q s)) :
    OrderedRatio p (ell (shift f w) p q w) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hw' : 0 < w := by rw [hw];positivity
  have e : w^2 = 1/(n:ℝ) := by rw [hw,div_pow,one_pow,Real.sq_sqrt hn'.le]
  intro x y hxy
  have he : w^2 * ((y-x)*p x*p y) ≤ p x*q y-p y*q x := by
    rw [e,one_div,inv_mul_le_iff₀ hn']
    exact h x y hxy
  unfold ell zed shift
  field_simp
  apply (div_le_div_iff_of_pos_right hw').2
  linarith only [he]

theorem frame_exists (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (hb : b = BL.variance f/n) (hw : w = 1/Real.sqrt n) :
    ∃ p q : ℝ → ℝ, Frame Z9R.base (shift f w) p q w b ∧
      Z9R.original f = wt Z9R.base p ∧ Z8F.law f = wt Z9R.base q := by
  obtain ⟨p,q,pm,qm,pn,qn,pe,qe,h⟩ := Z9R.information_pair hn hf
  letI := hf.sampling_prob
  letI := isProbabilityMeasure_map (μ:=sampling f) (CX.info_meas hf).aemeasurable
  letI : IsProbabilityMeasure (Z8F.law f) := Z7.lp (CX.info_meas hf)
  letI := law_prob hf b
  have hp : 0 < b := by rw [hb];positivity
  have hw' : 0 < w := by rw [hw];positivity
  have hx : Monotone (shift f w) := fun _ _ e =>
    mul_le_mul_of_nonneg_left (sub_le_sub_right e _) hw'.le
  obtain ⟨i,j,r,s⟩ := law_moments hn hf hv hp
  obtain ⟨k,t⟩ := smooth_mean i r w
  have ep : law f b = (wt Z9R.base p).map (shift f w) := by
    rw [push_law hf hv hb hw,pe];rfl
  have eq : smooth (law f b) w = (wt Z9R.base q).map (shift f w) := by
    rw [push_smooth hf hv hb hw,qe];rfl
  obtain ⟨ip,dp⟩ := normal pm pn (show (sampling f).map (information f) = wt Z9R.base p from pe)
  obtain ⟨iq,dq⟩ := normal qm qn (show Z8F.law f = wt Z9R.base q from qe)
  obtain ⟨ix,xp⟩ := map_moment pm pn hx.measurable ep (h:=fun x => x) measurable_id i r
  obtain ⟨iy,xq⟩ := map_moment qm qn hx.measurable eq (h:=fun x => x) measurable_id k t
  obtain ⟨iz,x2⟩ := map_moment pm pn hx.measurable ep (h:=fun x => x^2) (by fun_prop) j s
  exact ⟨p,q,⟨hw',hx,pm,qm,pn,qn,ip,iq,ix,iy,iz,dp,dq,xp,xq,x2,
    det_of_order hn hw h⟩,pe,qe⟩

end Planar.Z9
