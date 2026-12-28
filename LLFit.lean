import LLScale
import LLScalar

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LL
open Dimension ND BP Ref

variable {n : ℕ} {s u v a b t r C D ε : ℝ}
  {A B : Set (LI.E n)} {f : Space (n+1) → ℝ}

theorem small (hC : 0<C) (hU : Upper n C) (hG : Gap n) (hS : Shift n)
    (ha : IsCompact A) (ca : Convex ℝ A) (hb : IsCompact B) (cb : Convex ℝ B)
    (hv : volume.real A = 1) (hw : volume.real B = 1)
    (hm : volume.real (LI.middle A B)≤2) (hc : C*(volume.real (LI.middle A B)-1)≤1)
    {w : LI.Z n} (hr : 0<r) (hr' : r≤1)
    (he : LI.base A = (fun x => w+r • x) '' LI.base B) :
    ∃ z : LI.E n, volume.real (A \ ((fun x => z+x) '' B)) ≤
      coeff n C * Real.sqrt (volume.real (LI.middle A B)-1) := by
  let d : LI.E n := (w,0)
  let S := (fun x => d+x) '' (r • B)
  have hs : IsCompact S := (hb.smul r).image (continuous_const.add continuous_id)
  have cs : Convex ℝ S := (cb.smul r).translate d
  have hs' : LI.base A = LI.base S := he.trans (project B w r).symm
  have hs₀ : volume.real S = r^(n+1) := by
    rw [show S=(fun x => d+x) '' (r • B) from rfl,LK.vol_translate,volume_smul B hr.le,hw,mul_one]
  have hs₁ : volume.real S ≤ 1 := hs₀.trans_le (pow_le_one₀ hr.le hr')
  have hm' : volume.real (LI.middle A S) =
      volume.real (LI.middle A (r • B)) := by
    unfold S
    rw [LK.middle_shift,LK.vol_translate]
  have hu := hm'.trans_le (hU A B ha ca hb cb hv hw hm r hr hr')
  have hh : volume.real (LI.middle A S) ≤ 2 := by
    have hp := pow_le_one₀ (show 0 ≤ (1+r)/2 by positivity)
      (show (1+r)/2 ≤ 1 by linarith) (n:=n+1)
    linarith only [hu,hp,hc]
  have hl := mid_lower ha ca hs cs hs'
  obtain ⟨z,hz⟩ := hS A S ha ca hs cs hs' hv hs₁ hh
  rw [hv,hs₀] at hl
  rw [hs₀] at hz

  have hfinal := hz.trans (scalar hG hC hr hr' hl hu)
  obtain ⟨t,ht⟩ := enlarge ha cb hw hr hr' (((0 : LI.Z n),z)+d)
  refine ⟨t,ht.trans ?_⟩
  simpa only [S,image_image,add_assoc] using hfinal

theorem small_either (hC : 0<C) (hU : Upper n C) (hG : Gap n) (hS : Shift n)
    (ha : IsCompact A) (ca : Convex ℝ A) (hb : IsCompact B) (cb : Convex ℝ B)
    (hv : volume.real A = 1) (hw : volume.real B = 1)
    (hm : volume.real (LI.middle A B)≤2) (hc : C*(volume.real (LI.middle A B)-1)≤1)
    (h : Homothetic A B) :
    ∃ z : LI.E n, volume.real (A \ ((fun x => z+x) '' B)) ≤
      coeff n C * Real.sqrt (volume.real (LI.middle A B)-1) := by
  obtain ⟨w,r,hr,he⟩ := h
  rcases le_total r 1 with h|h
  · exact small hC hU hG hS ha ca hb cb hv hw hm hc hr h he
  rw [middle_comm] at hm hc ⊢
  obtain ⟨z,hz⟩ := small hC hU hG hS hb cb ha ca hw hv hm hc
    (inv_pos.mpr hr) (inv_le_one_of_one_le₀ h) (reverse hr he)
  exact ⟨-z,(swap ha hb (hv.trans hw.symm) z).trans_le hz⟩

theorem overlap (hC : 0<C) (hU : Upper n C) (hG : Gap n) (hS : Shift n) :
    LK.Overlap n Homothetic (coeff n C) := by
  intro A B ha ca hb cb h hv hw
  by_cases ht : volume.real (LI.middle A B)≤2 ∧ C*(volume.real (LI.middle A B)-1)≤1
  · exact small_either hC hU hG hS ha ca hb cb hv hw ht.1 ht.2 h
  refine ⟨0,le_trans (b:=1) ((measureReal_mono diff_subset ha.measure_lt_top.ne).trans_eq hv) ?_⟩
  rw [not_and_or] at ht
  rcases ht with ht|ht
  · have hm : (1:ℝ) ≤ Real.sqrt (volume.real (LI.middle A B)-1) :=
      Real.le_sqrt_of_sq_le (by linarith)
    exact one_le_mul_of_one_le_of_one_le (coeff_one n C) hm
  have hm : (1:ℝ) ≤ Real.sqrt (C*(volume.real (LI.middle A B)-1)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  rw [Real.sqrt_mul hC.le] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (coeff_sqrt n C) (Real.sqrt_nonneg _))

end Planar.LL
