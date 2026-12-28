import VLog
import PRPeakLevel

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V.Free
open BP Ref ND Dimension
variable {n : ℕ} {s c d R : ℝ} {f g : Space n → ℝ}
  {z : Space n} {K : Set (Space n)}


/-- The part of the reference lift removed before translating. -/
def lost (n : ℕ) (s c : ℝ) := Flat.small n s 0 (BP.time (-s) c)

/-- Mass of the plateau. -/
def top (n : ℕ) (s c : ℝ) := c^n / moment n (high s c) 0

theorem mass_scale (hs : 0 < 1+(n:ℝ)*s) (hd : 0 < d) :
    Flat.retain n s d * Real.exp d * Real.exp (s*d)^n * moment n (T s) 0 =
      moment n (high s (T (-s) d)) 0 := by
  have h := (Flat.ratio_density hs hd).2 0
  have hc := T_pos (-s) hd
  have ha := mass_pos (high_arc s hc.le) hs
  have hb := mass_pos (T_arc s) hs
  rw [Flat.p_formula,Flat.time_shift,flat,show high s (T (-s) d) 0 = T (-s) d by
    rw [BP.high,T_zero,zero_add],add_zero,neg_zero,Real.exp_zero,one_mul,neg_mul,
    Real.exp_neg,Real.exp_neg,mul_pow,inv_pow] at h
  field_simp at h
  apply mul_left_cancel₀ (pow_pos hc n).ne'
  linarith only [h]

theorem shell_scale (K : Set (Space n)) (z : Space n) (s d y : ℝ) :
    BL.shell (dilate K 0 (Real.exp (s*d))) z (T s (d+y)) =
      BL.shell K z (high s (T (-s) d) y) := by
  have he : T s (d+y)*Real.exp (s*d) = high s (T (-s) d) y := by
    rw [Flat.time_shift,neg_mul,Real.exp_neg]
    field_simp
  simp only [BL.shell, dilate, image_image,hom,smul_zero,add_zero,smul_smul,he]

theorem top_mass (hf : Law s f) (hn : 0 < n) (hc : 0 ≤ c)
    (hp : BL.ProfileOf f (high s c)) : M f * volume.real (level f 0) = top n s c := by
  obtain ⟨z,K,hK,h0,h⟩ := (PR.upper_geometric_iff hf hn hc).mp hp
  have he := (BL.model_volume hf (high_arc s hc)
    ((PR.upper_profile_iff hf hn hc).mp hp)).2 K z hK (fun t ht => h t ht.le)
  have hm : level f 0 = BL.shell K z c := by
    simpa only [BP.high,T_zero,zero_add] using h 0 (by simp)
  rw [hm,BL.shell_vol _ _ hc,top]
  apply (eq_div_iff (mul_ne_zero_iff.mp (he.trans_ne one_ne_zero)).2).mpr
  linear_combination c^n*he

end Planar.V.Free
