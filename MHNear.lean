import MHData
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane LB
variable {K P J Q D A B : Set (Space 2)}
  {s u v e t R a c M b : ℝ} {U W : ℝ → ℝ}
  {h : Set (Space 2) → ℝ}
attribute [local instance] LB.unit_prob

def readout (s u v : ℝ) (f : Space 2 → ℝ) (z : Space 2) (P : Set (Space 2)) :=
  (mixed (H s u v f z u) P - mixed (H s u v f z v) P) /
    (Real.sqrt (V.errorV s f)*LH.span s u v f)

def aligned (s u v : ℝ) (f : Space 2 → ℝ) (z : Space 2) (P Q : Set (Space 2)) :=
  (if 0 ≤ readout s u v f z P then (1:ℝ) else -1)*readout s u v f z Q

theorem aligned_abs (s u v : ℝ) (f : Space 2 → ℝ) (z : Space 2) (P Q : Set (Space 2)) :
    |aligned s u v f z P Q|=|readout s u v f z Q| := by
  rw [aligned,abs_mul]
  split <;> simp

theorem aligned_self (s u v : ℝ) (f : Space 2 → ℝ) (z : Space 2) (P : Set (Space 2)) :
    aligned s u v f z P P=|readout s u v f z P| := by
  unfold aligned
  split
  · rename_i h₀
    rw [one_mul,abs_of_nonneg h₀]
  · rename_i h₀
    rw [neg_one_mul,abs_of_neg (lt_of_not_ge h₀)]

theorem near_estimate (hs : 0<1+2*s) (hr : Roots 2 s u v) (he : 0<e) :
    ∀ᶠ f in near 2 s, ∀ z P, LocalEstimate (H s u v f z v) (aligned s u v f z P) e := by
  have hs' : 0<1+((2:ℕ):ℝ)*s := by norm_num;exact hs
  filter_upwards [near_data 2 s,near_cross (by decide) hs' hr,LH.finite hs' hr he]
    with f hf hk hh
  intro z P
  have hu : Body (H s u v f z u) := body (HG.body_solid hf.1 (scale_pos hf.1 hk.1)
    hk.2.1 z (MT.T_mem s hr.lo))
  have hv : PR.Solid (H s u v f z v) := HG.body_solid hf.1 (scale_pos hf.1 hk.1)
    hk.2.1 z (MT.T_mem s (hr.lo.trans hr.hi))
  refine ⟨hv,(H_unit hf.1 (by decide) hr.lo hr.hi hk.1 z).2,?_,?_,?_⟩
  · intro Q D hq hd
    unfold aligned readout
    rw [m_add hu hq hd,m_add (body hv) hq hd]
    ring
  · intro Q hq t ht
    unfold aligned readout
    rw [m_scale hu hq ht,m_scale (body hv) hq ht]
    ring
  intro Q R hq hR hsum
  have hl : 0 < Real.sqrt (V.errorV s f)*LH.span s u v f := mul_pos (Real.sqrt_pos.mpr hf.2) (sub_pos.mpr (LA.w_strict hk.2.1 hr.lo hr.hi))
  rw [aligned_abs,readout,abs_div,abs_of_pos hl]
  exact hh z Q R hq hR hsum

end Planar.LX
