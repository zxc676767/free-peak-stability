import NCIdentity
import JSRelative
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NC
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

def d (s u v : ℝ) (f : Space n → ℝ) := TS.deficit n s (recon s u v f)
def err (s u v : ℝ) (f : Space n → ℝ) := V.errorV s (recon s u v f)

theorem controlled (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    (fun f => ratioM s u v f - 1) =O[near n s] V.errorV s ∧
    (fun f => ratioM s u v f * d s u v f - TS.deficit n s f) =O[near n s] V.errorV s := by
  obtain ⟨A,_,hA⟩ := near_bound hn hs h
  constructor
  · refine isBigO_iff.mpr ⟨A,?_⟩
    filter_upwards [near_data n s,near_cross hn hs h,hA] with f hf hc ha
    rw [Real.norm_eq_abs,Real.norm_of_nonneg hf.2.le]
    exact (identity hn hs h hf.1 hc.2.2).2.1.trans ha.2.1
  · refine isBigO_iff.mpr ⟨(Center.mu n s+2)*A,?_⟩
    filter_upwards [near_data n s,near_cross hn hs h,hA] with f hf hc ha
    rw [Real.norm_eq_abs,Real.norm_of_nonneg hf.2.le,mul_assoc]
    have hm := (V.coeff_aux hs).1
    exact (identity hn hs h hf.1 hc.2.2).2.2.trans
      (mul_le_mul_of_nonneg_left ha.2.1 (by positivity))

theorem limits (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    Tendsto (ratioM s u v) (near n s) (𝓝 1) ∧
    Tendsto (d s u v) (near n s) (𝓝 0) ∧ Tendsto (err s u v) (near n s) (𝓝 0) := by
  obtain ⟨hr,hd⟩ := controlled hn hs h
  have hv := error_limit n s
  have hr' : Tendsto (ratioM s u v) (near n s) (𝓝 1) := by
    simpa using (hr.trans_tendsto hv).add_const 1
  have hd' : Tendsto (d s u v) (near n s) (𝓝 0) := by
    have ht := ((hd.trans_tendsto hv).add (deficit_limit hn hs)).div hr' one_ne_zero
    rw [zero_add,zero_div] at ht
    apply ht.congr'
    filter_upwards [near_data n s] with f hf
    rw [Pi.div_apply,sub_add_cancel,mul_div_cancel_left₀ _ (ratio_pos hn hs h hf.1).ne']
  refine ⟨hr',hd',?_⟩
  have ht := (hv.div hr' one_ne_zero).add (hd'.pow 2)
  simp only [zero_div,zero_pow (by decide : (2:ℕ)≠0),zero_add] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [near_data n s] with f hf
    have hg := (reconstruct hn hs hf.1 h.lo h.hi).1
    exact sub_nonneg.mpr (hg.var_sharp hn hs).1
  filter_upwards [near_data n s,near_cross hn hs h] with f hf hc
  rw [←sub_le_iff_le_add,Pi.div_apply,le_div_iff₀ (ratio_pos hn hs h hf.1)]
  unfold err d
  linarith only [(identity hn hs h hf.1 hc.2.2).1,slack_nn s u v f,sq_nonneg (TS.deficit n s f)]

theorem exact_energy (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    (fun f => slack s u v f + V.errorV s (recon s u v f) - V.errorV s f)
      =o[near n s] V.errorV s := by
  obtain ⟨hr,hd⟩ := controlled hn hs h
  obtain ⟨_,hg,he⟩ := limits hn hs h
  have hl := deficit_limit hn hs
  have h₁ := hg.add hl
  have h₂ := (hg.mul hl).add he
  simp only [zero_add,zero_mul] at h₁ h₂
  apply ((small_product h₁ hd).sub (small_product h₂ hr)).congr' _ EventuallyEq.rfl
  filter_upwards [near_data n s,near_cross hn hs h] with f hf hc
  dsimp only [d,err]
  linarith only [(identity hn hs h hf.1 hc.2.2).1]
end Planar.NC
