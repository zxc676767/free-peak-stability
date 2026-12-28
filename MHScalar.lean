import LXResult

noncomputable section
namespace Planar.LX

private theorem scalar_tangent {M t b x hP hQ e : ℝ} (hm : 0<M) (ht : 0<t)
    (hx : hP+t*hQ ≤ x+e*(4+t*4))
    (hx' : x^2≤M^2+2*t*b+t^2*4^2) :
    hQ-b/M ≤ (M-hP+e*(4+t*4))/t + t*8/M := by
  have h₁ : M*(x-M) ≤ t*b+t^2*8 := by
    linarith only [hx',sq_nonneg (x-M)]
  have h₂ := mul_le_mul_of_nonneg_left hx hm.le
  apply le_of_mul_le_mul_right _ (mul_pos ht hm)
  linarith only [h₁,h₂,congrArg (fun z => t*z) (div_mul_cancel₀ b hm.ne'),
    congrArg (fun z => M*z) (div_mul_cancel₀ (M-hP+e*(4+t*4)) ht.ne'),
    congrArg (fun z => t*z) (div_mul_cancel₀ (t*8) hm.ne')]

theorem scalar_dir {hQ hD hK hP M b t R e x y : ℝ}
    (hm : 0<M) (he : 0≤e) (ht : 0<t) (hr : 0≤R) (hr' : R≤4)
    (hk : |hK|≤2*e) (hs : hQ+hD=R*hK)
    (hx : hP+t*hQ ≤ x+e*(4+t*4))
    (hy : hP+t*hD ≤ y+e*(4+t*4))
    (hx' : x^2≤M^2+2*t*b+t^2*4^2)
    (hy' : y^2≤M^2-2*t*b+t^2*4^2) :
    |hQ-b/M| ≤ 8*e+(M-hP+e*(4+t*4))/t + t*8/M := by
  have hu := scalar_tangent hm ht hx hx'
  have hv := scalar_tangent (b:=-b) hm ht hy (by linarith only [hy'])
  rw [neg_div] at hv
  have hw : -(8*e) ≤ hQ+hD := by
    rw [hs]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hk).1 hr,
      mul_le_mul_of_nonneg_right hr' he]
  rw [abs_le]
  constructor <;> linarith only [hu,hv,hw,he]

theorem scalar_choose {ε M : ℝ} (hm : 0<M) (hε : 0<ε) :
    ∃ e t : ℝ, 0<e ∧ 0<t ∧ 8*e+(e+e*(4+t*4))/t + t*8/M < ε := by
  let t := ε*M/32
  have ht : 0<t := by unfold t;positivity
  let e := ε*t/(4*(12*t+5))
  have he : 0<e := by unfold e;positivity
  have hu : 8*e+(e+e*(4+t*4))/t = ε/4 := by
    unfold e
    field_simp
    ring
  have hv : t*8/M = ε/4 := by
    unfold t
    field_simp
    ring
  refine ⟨e,t,he,ht,?_⟩
  rw [hu,hv]
  linarith only [hε]

end Planar.LX

