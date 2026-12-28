import LHSurface

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}

/-- Finite-density version of the dual estimate before taking a Hausdorff
limit. All tests may be chosen after inspecting the density. -/
theorem finite (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) (he : 0<e) :
    ∀ᶠ f in near 2 s, ∀ z P R, Body P → 0≤R → Summand (H s u v f z v) P R →
      score s u v f z P ≤ length (H s u v f z v) P+e*R := by
  have he' := half_pos he
  obtain ⟨C,hC,hb⟩ := uniform hs h (show 1<1+e/2 by linarith)
  have hp := sub_pos.mpr (LA.w_strict (s:=s) le_rfl h.lo h.hi)
  have ht := (((error_limit 2 s).sqrt.const_mul C).div (span_limit hs h) hp.ne')
  rw [Real.sqrt_zero,mul_zero,zero_div] at ht
  filter_upwards [near_data 2 s,near_cross (by decide) hs h,hb,ht.eventually_lt_const he']
    with f hf hk hi hc
  intro z P R hP hR hsum
  have hB : PR.Solid (H s u v f z v) := HG.body_solid hf.1 (scale_pos hf.1 hk.1)
    hk.2.1 z (MT.T_mem s (h.lo.trans h.hi))
  have hh := (length_le hB hP).trans (hsum.bound hB)
  rw [diag hB,(H_unit hf.1 (by decide) h.lo h.hi hk.1 z).2,mul_one] at hh
  have hd := Real.sqrt_pos.mpr hf.2
  have hq : 0<span s u v f := sub_pos.mpr (LA.w_strict hk.2.1 h.lo h.hi)
  rw [score,div_le_iff₀ (mul_pos hd hq)]
  refine (hi z P R hP hR hsum).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hq).mp hc).le (mul_nonneg hd.le hR)
  have h₂ := mul_le_mul_of_nonneg_left hh (mul_nonneg he'.le (mul_pos hd hq).le)
  linarith only [h₁,h₂,congrArg (fun x => C*x*R) (Real.sq_sqrt hf.2.le)]

theorem finite_dual (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) (he : 0<e) :
    ∀ᶠ f in near 2 s, ∀ z P J p g k, Body P → Body J → 0≤p+g →
      let B := H s u v f z v
      mixed B P=p → P+J=(p+g) • B → mixed J P≤(p+k)*mixed J B →
      score s u v f z P ≤ min p (Real.sqrt (g*k))+e*(p+g) := by
  filter_upwards [near_data 2 s,near_cross (by decide) hs h,finite hs h he] with f hf hk hq
  intro z P J p g k hp hj hg B h₁ h₂ h₃
  have hB : PR.Solid B := HG.body_solid hf.1 (scale_pos hf.1 hk.1)
    hk.2.1 z (MT.T_mem s (h.lo.trans h.hi))
  have hv := (H_unit hf.1 (by decide) h.lo h.hi hk.1 z).2
  exact (hq z P (p+g) hp hg (summand_of_eq (body hB) hp hj hg h₂)).trans
    (add_le_add (sharp_length (body hB) hp hj hv h₁ hg h₂ h₃) le_rfl)

end Planar.LH
