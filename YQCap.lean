import YQMass
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YQ
open Dimension ND Ref HG BL HI
variable {n : ℕ} {s β B c D y : ℝ} {W : ℕ → Set (Space n)}
  {G g : ℕ → Space n → ℝ} {d l b : ℕ → ℝ} {X : ℕ → Space n}
variable {f q : Space n → ℝ} {K : Set (Space n)} {z : Space n}

/-- The contribution above the reference peak is confined to a window
of order c, and each section in that window has volume at most c^n |K|. -/
theorem cap (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hf : Law s f) (hq : Law s q) (hm : BL.mean q = Center.mu n s)
    (hk : PR.Solid K) (hc : 0≤c) (h₁ : c≤1/4) (h₂ : -s*c≤1/2)
    (he : ∀ t>0, slice q (M f) t = shell K z (T s t+c)) (hD : 0<D) :
    (∫ y in Iic 0, XU.density f q D y) ≤ 4*volume.real K*c^(n+1)/D := by
  let u := BP.time (-s) c
  obtain ⟨hu,ht⟩ := JGTV.inverse_offset hc (show -s*c<1 by linarith only [h₂])
  have hh := volume_formula hn hs hf hq hm hk hc he
  have hi := XU.density_int hf hq D
  have h₀ (y : ℝ) (hy : y < -u) : XU.density f q D y=0 := by
    have hy' := hy.trans_le (neg_nonpos.mpr hu)
    have ha := T_strict s hy
    rw [JGTV.reflect,show T (-s) u=c from ht] at ha
    rw [negative_density hf hq hD hy',hh,max_eq_right (by linarith only [ha] : T s y+c≤0),
      zero_pow hn.ne',zero_mul,zero_div,zero_mul]
  have hv (y : ℝ) (hy : y∈Ioo (-u) 0) :
      XU.density f q D y ≤ c^n*volume.real K/D*Real.exp (-y) := by
    rw [negative_density hf hq hD hy.2,hh]
    have hw : max (T s y+c) 0 ≤ c :=
      max_le (add_le_of_nonpos_left ((T_strict s hy.2).trans_eq (T_zero s)).le) hc
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) hw _) hk.pos.le) hD.le)
      (Real.exp_pos _).le
  have hu' := JGTV.split_height hu hi h₀ hv
  rw [← integral_add_compl (measurableSet_Iic (a:=(0:ℝ))) hi,compl_Iic] at hu'
  have ha := le_of_add_le_add_right hu'
  have hb := JGTV.offset_le hc h₁ h₂
  refine (ha.trans (mul_le_mul_of_nonneg_left hb (div_nonneg
    (mul_nonneg (pow_nonneg hc _) hk.pos.le) hD.le))).trans_eq ?_
  rw [pow_succ]
  ring

end Planar.YQ
