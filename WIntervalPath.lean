import WIntervalBlend

/-! The segment from the minimizing to the maximizing profile parametrizes
the W interval. The coefficients of its quadratic are nonnegative, hence
the parametrization is one-to-one unless the entire interval collapses. -/

noncomputable section
open Set
namespace Planar.WInterval
variable {q r H a b c p u : ℝ}

def pathW (q a c p b u : ℝ) := radiusW (blend (bent a c) (Dplus p b) u) q

theorem pathW_zero (q a c p b : ℝ) : pathW q a c p b 0 = radiusW (bent a c) q := by
  rw [pathW,blend_zero]

theorem pathW_one (q a c p b : ℝ) : pathW q a c p b 1 = radiusW (Dplus p b) q := by
  rw [pathW,blend_one]

theorem pathW_polynomial (hm : MinCandidate q r H a c) (hp : Candidate q r H p b)
    (hq : 0 < q) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ radiusW (Dplus p b) q = radiusW (bent a c) q + A + B ∧
      ∀ u : ℝ, pathW q a c p b u = radiusW (bent a c) q + u*A + u^2*B := by
  let z := fun t => c*hinge a t
  let w := zPlus p b
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : bent a c t = 1-t*z t := bent_eq a c ht.1
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : Dplus p b t = 1-t*w t := Dplus_as_z p b ht.1
  have hz : Nice z := (nice_const c).mul (nice_hinge hm.knot.1.le)
  have hw : Nice w := zPlus_nice p hp.knot
  have h0 := (hm.dataPair.moments hq hz hd).1.trans (hp.dataPair.moments hq hw he).1.symm
  let A := -2*piM q (fun t => (z t-w t)*z t)
  let B := piM q (fun t => (z t-w t)^2)
  have hpoly (u : ℝ) : pathW q a c p b u = radiusW (bent a c) q + u*A + u^2*B :=
    W_quadratic hd he hz hw h0 hq u
  have hend := hpoly 1
  rw [pathW_one,one_pow,one_mul,one_mul] at hend
  refine ⟨A,B,?_,(pi_zero_iff hq (hz.sub hw).sq (fun _ _ => sq_nonneg _)).1,hend,hpoly⟩
  have eB : B = piM q (fun t => ((1-Dplus p b t)/t - c*hinge a t)^2) := by
    apply pi_congr
    intro t ht
    rw [he t ht,sub_sub_cancel,mul_div_cancel_left₀ _ ht.1.ne']
    unfold z
    ring
  have hgap : B ≤ radiusW (Dplus p b) q - radiusW (bent a c) q :=
    eB.trans_le (hm.gap hq (Dplus_radius hp.initial hp.knot) hp.dataPair).2
  linarith only [hend,hgap]

theorem pathW_continuous (hm : MinCandidate q r H a c) (hp : Candidate q r H p b)
    (hq : 0 < q) : Continuous (pathW q a c p b) := by
  obtain ⟨A,B,_,_,_,he⟩ := pathW_polynomial hm hp hq
  rw [show pathW q a c p b = fun u => radiusW (bent a c) q + u*A + u^2*B from funext he]
  fun_prop

theorem pathW_strict (hm : MinCandidate q r H a c) (hp : Candidate q r H p b)
    (hq : 0 < q) (hlt : radiusW (bent a c) q < radiusW (Dplus p b) q) :
    StrictMonoOn (pathW q a c p b) (Ici (0:ℝ)) := by
  obtain ⟨A,B,hA,hB,hend,he⟩ := pathW_polynomial hm hp hq
  intro x hx y _ hxy
  have hs : x^2 < y^2 := pow_lt_pow_left₀ hxy hx (by norm_num)
  rw [he x,he y]
  rcases hA.eq_or_lt with ha|ha
  · have hb : 0 < B := by linarith only [hlt,hend,ha]
    exact add_lt_add_of_le_of_lt (by rw [← ha,mul_zero,mul_zero])
      (mul_lt_mul_of_pos_right hs hb)
  · exact add_lt_add_of_lt_of_le (add_lt_add_left (mul_lt_mul_of_pos_right hxy ha) _)
      (mul_le_mul_of_nonneg_right hs.le hB)

theorem pathW_image (hm : MinCandidate q r H a c) (hp : Candidate q r H p b)
    (hq : 0 < q) :
    pathW q a c p b '' Icc (0:ℝ) 1 =
      Icc (radiusW (bent a c) q) (radiusW (Dplus p b) q) := by
  apply Subset.antisymm
  · obtain ⟨A,B,hA,hB,hend,he⟩ := pathW_polynomial hm hp hq
    rintro _ ⟨x,hx,rfl⟩
    rw [he,hend]
    have hx2 : x^2 ≤ 1 := by nlinarith only [hx.1,hx.2]
    constructor
    · exact le_trans (le_add_of_nonneg_right (mul_nonneg hx.1 hA))
        (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hB))
    · exact add_le_add (add_le_add_left (mul_le_of_le_one_left hA hx.2) _)
        (mul_le_of_le_one_left hB hx2)
  · rw [← pathW_zero q a c p b,← pathW_one q a c p b]
    exact intermediate_value_Icc zero_le_one (pathW_continuous hm hp hq).continuousOn

theorem pathW_unique (hm : MinCandidate q r H a c) (hp : Candidate q r H p b)
    (hq : 0 < q) (hlt : radiusW (bent a c) q < radiusW (Dplus p b) q)
    {v : ℝ} (hv : v ∈ Icc (radiusW (bent a c) q) (radiusW (Dplus p b) q)) :
    ∃! u : ℝ, u ∈ Icc (0:ℝ) 1 ∧ pathW q a c p b u = v := by
  rw [← pathW_image hm hp hq] at hv
  obtain ⟨u,hu,he⟩ := hv
  exact ⟨u,⟨hu,he⟩,fun _ h => (pathW_strict hm hp hq hlt).injOn h.1.1 hu.1
    (h.2.trans he.symm)⟩

end Planar.WInterval
