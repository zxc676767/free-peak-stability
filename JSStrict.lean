import JSSmooth
import JSMatch

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem strict_at_origin (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    HasStrictDerivAt (V.loss n s) 1 0 ∧ HasStrictDerivAt (V.gap n s) 0 0 := by
  obtain ⟨hm,hg⟩ := smooth_pair hs
  have aux {x : ℝ} {F : ℝ → ℝ} (hF : ContDiffAt ℝ 1 F 0) (h₀ : F 0=0)
      (h : Tendsto (fun t => F t/t) (𝓝[>] 0) (𝓝 x)) : HasStrictDerivAt F x 0 := by
    have hd := hF.hasStrictDerivAt le_rfl
    have ht := hd.hasDerivAt.tendsto_slope_zero_right
    simp only [zero_add,h₀,sub_zero,smul_eq_mul,← div_eq_inv_mul] at ht
    rw [← tendsto_nhds_unique ht h]
    exact hd
  refine ⟨aux hm (by rw [V.loss,V.high_zero,ref_avg hs,sub_self]) (V.flat_limit hn hs).1,
    aux hg (V.gap_zero hs) ?_⟩
  have hp : Tendsto (fun t : ℝ => t^n) (𝓝[>] 0) (𝓝 (0^n)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).pow n
  have ht := (V.flat_limit hn hs).2.1.mul hp
  rw [zero_pow hn.ne',mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : 0<t := ht
  rw [pow_succ]
  field_simp
  exact mul_assoc _ _ _

theorem strict_comparison (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    (fun f => gloss s u v f-TS.deficit n s f) ~[near n s]
      (fun f => offsetF s u v f-matched s f) ∧
    (fun f => ggap s u v f-V.gap n s (matched s f)) =o[near n s]
      (fun f => offsetF s u v f-matched s f) := by
  have ht := (offset_limit hn hs h).prodMk_nhds (matched_limit hn hs)
  obtain ⟨hm,hg⟩ := strict_at_origin hn hs
  have hl := (HasStrictFDerivAt.isLittleO hm).comp_tendsto ht
  have hv := (HasStrictFDerivAt.isLittleO hg).comp_tendsto ht
  simp only [Function.comp_def,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,
    smul_eq_mul,mul_one,mul_zero,sub_zero] at hl hv
  refine ⟨IsLittleO.isEquivalent (hl.congr' ?_ EventuallyEq.rfl),hv⟩
  filter_upwards [near_matched hn hs one_pos] with f hf
  rw [hf.2.1]
  rfl

end Planar.JS
