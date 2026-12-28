import LMAbsorb
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LM
open Dimension LI
variable {n : ℕ} {r a b x y t : ℝ}

open LJ
theorem shift (n : ℕ) : LL.Shift n := by
  intro A B ha ca hb cb h va vb _
  let δ := volume.real (middle A B)-(1+volume.real B)/2
  by_cases hs : δ ≤ 1/16
  · let S : Base n := ⟨base A,base_compact ha,base_convex ca,base_pos ha ca va⟩
    let r := (1-volume.real B)/volume.real (base A)
    have hr : 0≤r := div_nonneg (sub_nonneg.mpr vb) S.pos.le
    have he : volume.real (base A)*r=1-volume.real B :=
      mul_div_cancel₀ _ S.pos.ne'
    have hp := augmented ha ca hb cb h va hr he
    have hm := middle_compact ha hb
    have hc := area hm (middle_convex ca cb)
    have hf := add_mass _ (base_compact hm) (intHi hm) (intLo hm) (r/2)
    rw [hc,middle_base ca h] at hf
    have hd : (∫ x in base A, hi (middle A B) x+r/2+lo (middle A B) x)-1 = δ := by
      rw [hf]
      unfold δ
      linarith only [he]
    have hh := hp.small (hd.trans_le hs)
    let z := mean S (fun x => hi A x-(hi B x+r))
    refine ⟨z,((translated ha ca hb cb h z).trans (absorb ha hb h hr z)).trans ?_⟩
    rw [he,abs_of_nonneg (sub_nonneg.mpr vb)]
    refine add_le_add (hh.trans ?_) le_rfl
    change 2000*2^n * Real.sqrt ((∫ x in base A,
       hi (middle A B) x+r/2+lo (middle A B) x)-1) ≤ 8000*2^n * Real.sqrt δ
    rw [hd]
    gcongr
    norm_num
  refine ⟨0,?_⟩
  refine (measureReal_mono diff_subset ha.measure_lt_top.ne).trans ?_
  rw [va]
  have hh : 1/4 ≤ Real.sqrt δ := Real.le_sqrt_of_sq_le (by linarith)
  have hn : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  refine le_add_of_le_of_nonneg ?_ (abs_nonneg _)
  change 1 ≤ 8000*2^n*Real.sqrt δ
  linarith only [mul_le_mul hn hh (by norm_num) (by positivity)]

end Planar.LM
