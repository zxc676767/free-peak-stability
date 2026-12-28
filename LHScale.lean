import LHNearby
import LHContinuity

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}

def score (s u v : ℝ) (f : Space 2 → ℝ) (z : Space 2) (P : Set (Space 2)) :=
  deviation (H s u v f z u) (H s u v f z v) P /
    (Real.sqrt (V.errorV s f)*span s u v f)

def control (r R C α δ : ℝ) (A P K : Set (Space 2)) :=
  (r*α*length A P+(r*α+Real.sqrt (2*C))*R*length A K+
    14*C*δ*R*mixed A K)/α

theorem span_limit (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) :
    Tendsto (span s u v) (near 2 s) (𝓝 (LA.w s 0 u-LA.w s 0 v)) := by
  have ht (y : ℝ) (hy : 0<y) : Tendsto (fun f => LA.w s (offsetF s u v f) y)
      (near 2 s) (𝓝 (LA.w s 0 y)) :=
    ((offset_limit (by decide) hs h).const_add _).inv₀ (by simpa using (T_pos s hy).ne')
  exact (ht _ h.lo).sub (ht _ (h.lo.trans h.hi))

theorem normalized (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) (hr : 1<r) :
    ∃ C>0, ∀ᶠ f in near 2 s, ∀ z P K R, Body P → Body K → 0≤R →
      Summand K P R → score s u v f z P ≤
      control r R C (span s u v f) (Real.sqrt (V.errorV s f)) (H s u v f z v) P K := by
  obtain ⟨C,hC,ht⟩ := nearby hs h hr
  refine ⟨C,hC,?_⟩
  filter_upwards [near_data 2 s,near_cross (by decide) hs h,ht] with f hf hk hw
  intro z P K R hP hK hR hm
  have hp := hf.2
  have hq : 0<span s u v f := sub_pos.mpr (LA.w_strict hk.2.1 h.lo h.hi)
  rw [score,control,← div_div,div_le_div_iff_of_pos_right hq,div_le_iff₀
    (Real.sqrt_pos.mpr hp)]
  refine (hw z P K R hP hK hR hm).trans_eq ?_
  rw [← mul_assoc 2 C (V.errorV s f),Real.sqrt_mul (by positivity : 0≤2*C)]
  have hq' := Real.sq_sqrt hp.le
  linear_combination -14*C*R*mixed (H s u v f z v) K * hq'

end Planar.LH
