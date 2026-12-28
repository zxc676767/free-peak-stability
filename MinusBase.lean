import Optimum

/-! Arbitrary hinge knots, without assuming feasibility of a constructed
slope. Both prescribed moments are linear in the slope. The lower-bound
comparison is stated on the original radius class. -/

noncomputable section
open MeasureTheory Set Filter
namespace Planar
variable {D : ℝ → ℝ} {q r H a c : ℝ}

structure MinCandidate (q r H a c : ℝ) : Prop where
  knot : a ∈ Ioo (0:ℝ) 1
  slope : 0 < c
  cap : c*(1-a) ≤ 1
  dataPair : Prescribed (bent a c) q r H

theorem bent_mStar (c : ℝ) (hq : 0 < q) (ha : a ∈ Ioo (0:ℝ) 1) :
    mStar (bent a c) q = 1-c*rho q (hinge a) := by
  rw [mStar_via_rho ((nice_const c).mul (nice_hinge ha.1.le))
    (fun _ ht => bent_eq _ _ ht.1) hq, rho_mul]

theorem bent_radiusH (c : ℝ) (hq : 0 < q) (ha : a ∈ Ioo (0:ℝ) 1) :
    radiusH (bent a c) q = c*(piM q (hinge a)-rho q (hinge a)) := by
  rw [radiusH,bent_mStar c hq ha,bent_mStar c (by linarith : 0 < q+1) ha,
    show rho (q+1) (hinge a) = piM q (hinge a) by simp [rho,piM]]
  ring

theorem radiusW_eq_auxW {z : ℝ → ℝ} (q : ℝ)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, D t = 1-t*z t) : radiusW D q = auxW q z := by
  have hz (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : (1-D t)/t = z t := by
    rw [he t ht,sub_sub_cancel,mul_div_cancel_left₀ _ ht.1.ne']
  unfold radiusW auxW
  rw [rho_congr (g:=z) q hz,pi_congr (g:=fun t => z t^2) q
    (fun t ht => congrArg (fun y : ℝ => y^2) (hz t ht))]

theorem bent_auxW (a c q : ℝ) : radiusW (bent a c) q = auxW q (fun t => c * hinge a t) :=
  radiusW_eq_auxW q (fun _ ht => bent_eq _ _ ht.1)

theorem bent_radiusW (c : ℝ) (_hq : 0 < q) (_ha : a ∈ Ioo (0:ℝ) 1) :
    radiusW (bent a c) q = c^2*(piM q (fun t => (hinge a t)^2)-rho q (hinge a)^2) := by
  rw [bent_auxW,auxW,rho_mul]
  simp_rw [mul_pow]
  rw [pi_mul]
  ring

theorem Prescribed.moments {z : ℝ → ℝ} (hp : Prescribed D q r H) (hq : 0 < q)
    (hz : Nice z) (he : ∀ t ∈ Ioo (0:ℝ) 1, D t = 1-t*z t) :
    rho q z = 1-r ∧ piM q z = 1-r+H := by
  have h0 := mStar_via_rho hz he hq
  have h1 := mStar_via_rho hz he (by linarith : 0 < q+1)
  rw [show rho (q+1) z = piM q z by simp [rho,piM]] at h1
  have hend := hp.2
  unfold radiusH at hend
  constructor <;> linarith only [hp.1,hend,h0,h1]

theorem MinCandidate.matches (h : MinCandidate q r H a c) (hq : 0 < q) :
    c*rho q (hinge a) = 1-r ∧ c*piM q (hinge a) = 1-r+H := by
  have e := h.dataPair.moments hq ((nice_const c).mul (nice_hinge h.knot.1.le))
    (fun _ ht => bent_eq _ _ ht.1)
  rwa [rho_mul,pi_mul] at e

theorem MinCandidate.optimal (h : MinCandidate q r H a c) (hq : 0 < q)
    (hd : Radius D) (hp : Prescribed D q r H) :
    radiusW (bent a c) q ≤ radiusW D q ∧
      (radiusW D q = radiusW (bent a c) q ↔ ∀ t ∈ Ioo (0:ℝ) 1, D t = bent a c t) := by
  obtain ⟨μ,hμ,_,he⟩ := hd.law
  obtain ⟨h0,h1⟩ := hp.moments hq (nice_cdfL μ) he
  obtain ⟨e0,e1⟩ := h.matches hq
  obtain ⟨hb,hE⟩ := matched_bound hq h.knot.1.le h.slope.le (nice_cdfL μ)
    (fun t _ => (cdfL_mem μ t).1) (h0.trans e0.symm) (h1.trans e1.symm)
  rw [bent_auxW,radiusW_eq_auxW q he,hE]
  refine ⟨hb,?_⟩
  constructor
  · intro ha t ht
    rw [he t ht,bent_eq a c ht.1,cdfL_ae_upgrade hinge_cont ha t ht]
  · intro e
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    have hh := e t ht
    rw [he _ ht,bent_eq a c ht.1] at hh
    exact mul_left_cancel₀ ht.1.ne' (sub_right_injective hh)

end Planar
