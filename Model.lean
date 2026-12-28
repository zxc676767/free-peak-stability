import Delta

/-! Exact attainment in (8.5) for the affine level radius.
All differentiation is performed with the profile parameter r fixed. -/
noncomputable section

namespace Planar.Delta

theorem dU (r q : ℝ) : HasDerivAt (fun v => U v r) (B q r) q := by
  have i := hasDerivAt_id' q
  have h₁ := ((i.const_sub 1).mul_const r).const_sub 1
  have h₂ := ((i.mul (i.const_sub 1)).mul_const (r^2)).div_const 2
  convert h₁.sub h₂ using 1
  unfold B
  ring

theorem dB (r q : ℝ) : HasDerivAt (fun v => B v r) (r^2) q := by
  have h := ((hasDerivAt_id' q).const_mul (2:ℝ)).sub_const 1
  convert ((h.mul_const (r^2)).div_const 2).const_add r using 1
  ring

theorem uniform_det (r q : ℝ) :
    detAt (fun v => U v r) q = sharpR q r := by
  have hd : deriv (fun v => U v r) = fun v => B v r :=
    funext fun x => (dU r x).deriv
  rw [detAt, hd, (dB r q).deriv]
  unfold U B sharpR
  ring

/-- For D(t)=1-(1-r)t the nominal knot b is immaterial.
This equality includes the atom r² at level one. -/
theorem affine_integral (r b : ℝ) {v : ℝ} (hv : 0 < v) :
    profileP (1-r) 0 b v = U v r := by
  rw [profileP_eval _ _ _ hv]
  unfold U
  ring

/-- A single affine model attains the same constraint and determinant
bound for every positive exponent. The universal lower bound has a
separate range of exponents and separate hypotheses. -/
theorem affine_attainment (r b : ℝ) {q : ℝ} (hq : 0 < q) :
    profileRHW (1-r) 0 b q = (r,0,0) ∧
    detAt (profileP (1-r) 0 b) q = sharpR q r := by
  constructor
  · simp [profileRHW]
  · rw [detAt_congr hq (fun _ hv => affine_integral r b hv), uniform_det]

theorem uniform_det_zero_iff {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) :
    detAt (fun v => U v r) q = 0 ↔ r = 0 := by
  rw [uniform_det, sharpR]
  constructor
  · intro h
    by_contra hn
    have hp := lt_of_le_of_ne hr (Ne.symm hn)
    have ht : 0 < q*r^3 + (q^2+(1-q)^2)*r^4/4 := by positivity
    exact ht.ne' h
  · rintro rfl
    ring

end Planar.Delta
