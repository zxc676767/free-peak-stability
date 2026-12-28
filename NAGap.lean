import NAOrder
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NA
open Dimension ND Ref JS HG HI
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

theorem nested_delta (ha : IsCompact A) (hb : IsCompact B) (he : A⊆B) :
    HG.delta A B = volume.real B - volume.real A := by
  rw [HG.delta,measureReal_diff he ha.measurableSet hb.measure_lt_top.ne,
    Set.diff_eq_empty.mpr he,measureReal_empty,zero_add]

theorem pred_compact (hf : Law s f) (hu : 0<u) (hv : u<v) (y : ℝ) :
    IsCompact (prediction s u v f y) :=
  family_compact (PR.level_solid hf hu) (PR.level_solid hf (hu.trans hv)) _ _ _ _

theorem point_bound (hn : 0<n) (hf : Law s f)
    (h : Cross s u v (profile s f) (secant s u v f)) (hy : 0<y) :
    M f * HG.delta (level f y) (prediction s u v f y) ≤
      |secant s u v f y ^ n - profile s f y ^ n| := by
  have hp := pred_compact hf h.left h.right y
  have hc := hf.level_compact y
  have he := rad_pow hn hf (prediction s u v f y)
  rw [profile_pow hf hn]
  rcases order hn hf h hy with ⟨hi,hl⟩ | ⟨hi,hl⟩
  · rw [nested_delta hc hp hi,mul_sub,←he]
    exact le_trans (sub_le_sub (pow_le_pow_left₀
      (Real.rpow_nonneg (mul_nonneg hf.M_eq.1.le measureReal_nonneg) _) hl n) le_rfl) (le_abs_self _)
  · rw [HG.delta_symm,nested_delta hp hc hi,mul_sub,←he,←abs_sub_comm]
    exact le_trans (sub_le_sub le_rfl (pow_le_pow_left₀ (h.second.pos y hy).le hl n))
      (le_abs_self _)

def priceGap (s u v a : ℝ) (A B : Set (Space n)) (g : Space n → ℝ) (y : ℝ) :=
  HG.delta (family s u v A B y) (HI.slice g a y) * (a*Real.exp (-y))

def penalty (s u v : ℝ) (f : Space n → ℝ) :=
  (Ioi (0:ℝ)).indicator (fun x => |JS.diff n (profile s f) (secant s u v f) x|)

theorem gap_bound (hn : 0<n) (hf : Law s f)
    (h : Cross s u v (profile s f) (secant s u v f)) (hg : Law s g) :
    ∀ᵐ y : ℝ, |priceGap s u v (M f) (level f u) (level f v) g y - gap (M f) f g y| ≤
      penalty s u v f y := by
  filter_upwards [show ∀ᵐ y : ℝ, y ≠ 0 from by rw [ae_iff]; simp] with y hy
  rw [gap_slice hf.M_eq.1 hf hg]
  change |HG.delta (prediction s u v f y) (HI.slice g (M f) y) * _ -
    HG.delta (level f y) (HI.slice g (M f) y) * _| ≤ _
  rcases lt_or_gt_of_ne hy with hy|hy
  · have h₁ : level f y = ∅ := by
      apply Set.eq_empty_of_subset_empty
      intro x hx
      have ht : M f < M f*Real.exp (-y) :=
        lt_mul_of_one_lt_right hf.M_eq.1 (Real.one_lt_exp_iff.mpr (neg_pos.mpr hy))
      exact False.elim <| (not_le.mpr ht) (le_trans hx (hf.M_eq.2 x))
    have h₂ : prediction s u v f y = ∅ := if_neg (not_lt.mpr hy.le)
    rw [h₁,h₂,sub_self,abs_zero,penalty,indicator_of_not_mem (show y ∉ Ioi (0:ℝ) from not_lt.mpr hy.le)]
  have ha := hf.level_compact y
  have hb := pred_compact hf h.left h.right y
  have hc : IsCompact (HI.slice g (M f) y) := hg.compact_ge (mul_pos hf.M_eq.1 (Real.exp_pos _))
  have ht := HG.delta_triangle hb ha hc
  rw [HG.delta_symm (prediction _ _ _ _ _) (level f y)] at ht
  have hd : |HG.delta (prediction s u v f y) (HI.slice g (M f) y) -
      HG.delta (level f y) (HI.slice g (M f) y)| ≤ HG.delta (level f y) (prediction s u v f y) :=
    abs_sub_le_iff.mpr ⟨by linarith only [ht],by linarith only [HG.delta_triangle ha hb hc]⟩
  rw [←sub_mul,abs_mul,abs_of_pos (mul_pos hf.M_eq.1 (Real.exp_pos _)),penalty,
    indicator_of_mem (show y∈Ioi (0:ℝ) from hy),JS.diff,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact le_trans (mul_le_mul_of_nonneg_right hd (mul_pos hf.M_eq.1 (Real.exp_pos _)).le) (by
    linarith only [mul_le_mul_of_nonneg_left (point_bound hn hf h hy) (Real.exp_pos (-y)).le])
end Planar.NA
