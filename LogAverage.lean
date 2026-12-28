import Mellin
import Chord

/-! The normalized logarithmic cutoff integrals. Differentiating
v ∫₀ᵗ s^(v-1) ds = t^v twice avoids any boundary term at zero.
The second test function changes sign, so a separate comparison is used. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Compare

variable {X : ℝ → ℝ} {q t : ℝ}

def hlog (q t : ℝ) := (Real.log t)^2 + 2 * Real.log t / q

theorem log_int (hX : Nice X) (hq : 0 < q) :
    Integrable (wt q (fun s => X s * (-Real.log s))) unitM := by
  apply (mellin_integrable hX 1 hq).neg.congr
  filter_upwards with s
  simp [wt]

theorem log2_int (hX : Nice X) (hq : 0 < q) :
    Integrable (wt q (fun s => X s * hlog q s)) unitM := by
  apply ((mellin_integrable hX 2 hq).add
    ((mellin_integrable hX 1 hq).const_mul (2/q))).congr
  filter_upwards with s
  simp only [Pi.add_apply, wt, hlog]
  ring

private def cutoff (t : ℝ) := (Ioo (0:ℝ) t).indicator (fun _ => (1:ℝ))

private lemma prefix_nice (t : ℝ) : Nice (cutoff t) := by
  refine ⟨measurable_const.indicator measurableSet_Ioo, 1, fun s _ => ?_⟩
  by_cases h : s ∈ Ioo (0:ℝ) t <;> simp [cutoff, h]

private lemma prefix_M (ht : t ∈ J) (q : ℝ) (f : ℝ → ℝ) :
    M (fun s => cutoff t s * f s) q =
    ∫ s in (0:ℝ)..t, s^(q-1)*f s := by
  have he : (fun s => s^(q-1) * (cutoff t s * f s)) =
      (Ioo (0:ℝ) t).indicator (fun s => s^(q-1)*f s) := by
    ext s
    by_cases h : s ∈ Ioo (0:ℝ) t <;> simp [cutoff, h]
  rw [M, he, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr
    (Ioo_subset_Ioo le_rfl ht.2.le), intervalIntegral.integral_of_le ht.1.le,
    integral_Ioc_eq_integral_Ioo]

private lemma prefix_eval (ht : t ∈ J) (hq : 0 < q) :
    q * M (cutoff t) q = t^q := by
  have h := prefix_M ht q (fun _ => 1)
  simp only [mul_one] at h
  rw [h, integral_rpow (Or.inl (by linarith : -1 < q-1)), sub_add_cancel,
    Real.zero_rpow hq.ne', sub_zero, mul_div_cancel₀ _ hq.ne']

private lemma prefix_first (ht : t ∈ J) (hq : 0 < q) :
    M (cutoff t) q + q * deriv (M (cutoff t)) q = t^q * Real.log t := by
  have hm := (mellin_jet (prefix_nice t) hq).1.hasDerivAt
  have he : (fun x : ℝ => t^x) =ᶠ[𝓝 q] fun x => x * M (cutoff t) x :=
    (eventually_gt_nhds hq).mono fun _ hx => (prefix_eval ht hx).symm
  have hd := (((hasDerivAt_id' q).mul hm).congr_of_eventuallyEq he).unique
    (Real.hasStrictDerivAt_const_rpow ht.1 q).hasDerivAt
  simpa only [one_mul] using hd

private lemma prefix_second (ht : t ∈ J) (hq : 0 < q) :
    2 * deriv (M (cutoff t)) q + q * deriv (deriv (M (cutoff t))) q =
      t^q * (Real.log t)^2 := by
  obtain ⟨hm, hd, _, _⟩ := mellin_jet (prefix_nice t) hq
  have he : (fun x : ℝ => t^x * Real.log t) =ᶠ[𝓝 q]
      fun x => M (cutoff t) x + x * deriv (M (cutoff t)) x :=
    (eventually_gt_nhds hq).mono fun _ hx => (prefix_first ht hx).symm
  have hh := (hm.hasDerivAt.add ((hasDerivAt_id' q).mul hd.hasDerivAt)).congr_of_eventuallyEq he
  have h := hh.unique ((Real.hasStrictDerivAt_const_rpow ht.1 q).hasDerivAt.mul_const (Real.log t))
  linarith only [h]

theorem avg_log (hq : 0 < q) (ht : t ∈ J) :
    avg q (fun s => -Real.log s) t = -Real.log t + 1/q := by
  have h := prefix_first ht hq
  rw [(mellin_jet (prefix_nice t) hq).2.2.1, prefix_M ht] at h
  simp only [avg, wt, mul_neg, intervalIntegral.integral_neg]
  have hh := Real.rpow_pos_of_pos ht.1 q
  field_simp
  linear_combination -q*h + prefix_eval ht hq

theorem avg_log2 (hq : 0 < q) (ht : t ∈ J) :
    avg q (hlog q) t = (Real.log t)^2 := by
  have h := prefix_second ht hq
  obtain ⟨_, _, h₁, h₂⟩ := mellin_jet (prefix_nice t) hq
  rw [h₂, h₁, prefix_M ht, prefix_M ht] at h
  have hi (k : ℕ) : IntervalIntegrable
      (fun s : ℝ => s^(q-1) * (Real.log s)^k) volume 0 t := by
    simpa only [one_mul] using
      interval (mellin_integrable nice_one k hq) le_rfl ht.1.le ht.2.le
  have hh := hi 1
  simp only [pow_one] at hh
  have hw : wt q (hlog q) = fun s =>
      s^(q-1)*(Real.log s)^2 + (2/q)*(s^(q-1)*Real.log s) := by
    ext s
    unfold wt hlog
    ring
  rw [avg, hw, intervalIntegral.integral_add (hi 2) (hh.const_mul _),
    intervalIntegral.integral_const_mul, div_eq_iff (Real.rpow_pos_of_pos ht.1 q).ne',
    mul_add, ← mul_assoc, mul_div_cancel₀ _ hq.ne']
  linarith only [h]


private lemma avg_compare {w : ℝ → ℝ} {c : ℝ} (hq : 0 < q) (ht : t ∈ J)
    (hi : Integrable (wt q (fun s => c * w s)) unitM)
    (hj : Integrable (wt q (fun s => X s * w s)) unitM)
    (hle : ∀ s ∈ Ioo (0:ℝ) t, c * w s ≤ X s * w s) :
    c * avg q w t ≤ avg q (fun s => X s * w s) t := by
  have h : avg q (fun s => c * w s) t ≤ avg q (fun s => X s * w s) t := by
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg ht.1.le _)
    apply mul_le_mul_of_nonneg_left _ hq.le
    apply intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le
      (interval hi le_rfl ht.1.le ht.2.le) (interval hj le_rfl ht.1.le ht.2.le)
    exact fun s hs => mul_le_mul_of_nonneg_left (hle s hs) (Real.rpow_nonneg hs.1.le _)
  have hw : wt q (fun s => c * w s) = fun s => c * wt q w s := by
    ext s
    unfold wt
    ring
  refine le_trans (le_of_eq ?_) h
  rw [avg, avg, hw, intervalIntegral.integral_const_mul]
  ring

theorem avg_log_lower (hX : Nice X) (ha : AntitoneOn X J) (hq : 0 < q) (ht : t ∈ J) :
    X t * (-Real.log t + 1/q) ≤ avg q (fun s => X s * (-Real.log s)) t := by
  rw [← avg_log hq ht]
  apply avg_compare hq ht (log_int (nice_const (X t)) hq) (log_int hX hq)
  intro s hs
  have hs' : s ∈ J := ⟨hs.1, hs.2.trans ht.2⟩
  exact mul_le_mul_of_nonneg_right (ha hs' ht hs.2.le)
    (neg_nonneg.mpr (Real.log_nonpos hs.1.le hs'.2.le))

theorem avg_log2_lower (hX : Nice X) (ha : AntitoneOn X J) (hq : 0 < q) (ht : t ∈ J) :
    X t * (Real.log t)^2 ≤ avg q (fun s => X s * hlog q s) t := by
  let u := Real.exp (-2/q)
  have hm : min u t ∈ J :=
    ⟨lt_min (Real.exp_pos _) ht.1, lt_of_le_of_lt (min_le_right _ _) ht.2⟩
  apply le_trans (mul_le_mul_of_nonneg_right (ha hm ht (min_le_right _ _)) (sq_nonneg _))
  rw [← avg_log2 hq ht]
  apply avg_compare hq ht (log2_int (nice_const (X (min u t))) hq) (log2_int hX hq)
  intro s hs
  have hs' : s ∈ J := ⟨hs.1, hs.2.trans ht.2⟩
  have hl := Real.log_nonpos hs'.1.le hs'.2.le
  have hfac : hlog q s = Real.log s * (Real.log s + 2/q) := by unfold hlog; ring
  rw [hfac]
  rcases le_total s u with hsu | hus
  · have h := Real.log_le_log hs.1 hsu
    rw [show u = Real.exp (-2/q) by rfl, Real.log_exp, neg_div] at h
    exact mul_le_mul_of_nonneg_right (ha hs' hm (le_min hsu hs.2.le))
      (mul_nonneg_of_nonpos_of_nonpos hl (by linarith))
  · have h := Real.log_le_log (Real.exp_pos _) hus
    rw [Real.log_exp, neg_div] at h
    exact mul_le_mul_of_nonpos_right (ha hm hs' ((min_le_left _ _).trans hus))
      (mul_nonpos_of_nonpos_of_nonneg hl (by linarith))

end Planar.Compare
