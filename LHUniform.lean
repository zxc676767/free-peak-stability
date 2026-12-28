import LHBridge
import LHFour

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}

theorem prepare (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) (ha : 0<a) (b : ℝ) :
    ∃ C>0, ∀ᶠ f in near 2 s, ∀ z,
      let D := H s u v f z
      let e := C*V.errorV s f
      mixed (D u) (D v) ∈ Icc 1 (1+e) ∧
      ∀ x ∈ Icc a b, 1-e ≤ mixed (D x) (D v) := by
  obtain ⟨C,hC,hC'⟩ := near_volumes (by decide) hs h ha b
  obtain ⟨K,hK,hK'⟩ := near_bm (by decide) hs h
  refine ⟨C+2*K,by positivity,?_⟩
  filter_upwards [near_data 2 s,near_cross (by decide) hs h,hC',hK'] with f hf hk hV hM
  intro z D e
  have hS (m) (hm : 0<m) : PR.Solid (D m) :=
    HG.body_solid hf.1 (scale_pos hf.1 hk.1) hk.2.1 z (MT.T_mem s hm)
  have hU := hS _ h.lo
  have hB := hS _ (h.lo.trans h.hi)
  obtain ⟨hu,hv⟩ := H_unit hf.1 (by decide) h.lo h.hi hk.1 z
  refine ⟨⟨mixed_ge hU hB hu hv,?_⟩,?_⟩
  · have hh := midpoint hU hB hu hv
    have he := (hM z (1/2) (by constructor <;> norm_num)).2
    change volume.real (mix (D u) (D v) (1/2))≤_ at he
    unfold e
    linarith only [hh,he,mul_pos hC hf.2]
  intro x hx
  have hX := hS x (ha.trans_le hx.1)
  refine le_trans ?_ (mixed_lower (body hX) (body hB))
  rw [show volume.real (D v)=1 from hv,Real.sqrt_one,mul_one]
  have h₁ : |volume.real (D x)-1| ≤ C*V.errorV s f := hV z x hx
  let m := Real.sqrt (volume.real (D x))
  have hm : m^2=volume.real (D x) := Real.sq_sqrt measureReal_nonneg
  have hm' : 0≤m := Real.sqrt_nonneg _
  change 1-e≤m
  unfold e
  rcases le_or_gt 1 m with h₁'|h₁'
  · linarith only [h₁',mul_pos hC hf.2,mul_pos hK hf.2]
  linarith only [hm,(abs_le.mp h₁).1,mul_le_mul_of_nonneg_right h₁'.le hm',mul_pos hK hf.2]

end Planar.LH
