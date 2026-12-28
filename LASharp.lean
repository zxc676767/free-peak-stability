import LASeparation
import LAPositive

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LA
open Dimension ND BP Ref CX JS JGTV
variable {s u v a b x y t l r c d e : ℝ} {z : Space 2} {f : Space 2 → ℝ}

theorem gap_star (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) (hr : 1<r) :
    ∃ a b, 0<a ∧ a≤u ∧ v≤b ∧
    ∀ᶠ f in near 2 s, ∀ z, ∃ x y, Star u v a b x y ∧
      gap (H s u v f z x) (H s u v f z y) <
      r*V.errorV s f*(w s (offsetF s u v f) x-w s (offsetF s u v f) y)^2 := by
  obtain ⟨l,hl,hlr⟩ := exists_between hr
  obtain ⟨a,b,ha,hu,hv,hw⟩ := star_bound hs h hl
  obtain ⟨d,hd,hd'⟩ := separation hs h
  obtain ⟨C,hC,hC'⟩ := near_volumes (by decide) hs h ha b
  have hp := sub_pos.mpr hlr
  have ht := (error_limit 2 s).const_mul ((2*C)^2)
  rw [mul_zero] at ht
  refine ⟨a,b,ha,hu,hv,?_⟩
  filter_upwards [near_data 2 s,hw,hC',hd',ht.eventually
    (eventually_lt_nhds (mul_pos hp hd))] with f hf hf' hc hd'' he
  intro z
  obtain ⟨x,y,hs',hxy⟩ := hf' z
  obtain ⟨hx,hy,h₁,h₂⟩ := hs'.bounds h hu hv
  have hu' := (le_of_lt he).trans (mul_le_mul_of_nonneg_left
    (hd'' x y (ha.trans_le hx.1) h₁ h₂) hp.le)
  refine ⟨x,y,hs',(gap_compare (hc z x hx) (hc z y hy)).trans_lt ?_⟩
  linarith only [hxy,mul_le_mul_of_nonneg_right hu' hf.2.le]

def ratio (s u v : ℝ) (f : Space 2 → ℝ) (z : Space 2) (x y : ℝ) :=
  gap (H s u v f z x) (H s u v f z y) /
    (V.errorV s f*(w s (offsetF s u v f) x-w s (offsetF s u v f) y)^2)

/-- The time window is fixed before the input density is chosen. -/
theorem sharp (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) (hr : 1<r) :
    ∃ a b, 0<a ∧ a≤u ∧ v≤b ∧
    ∀ᶠ f in near 2 s, ∀ z, ∃ x y, Star u v a b x y ∧ ratio s u v f z x y ∈ Ico 0 r := by
  obtain ⟨a,b,ha,hu,hv,hw⟩ := gap_star hs h hr
  refine ⟨a,b,ha,hu,hv,?_⟩
  filter_upwards [near_data 2 s,near_cross (by decide) hs h,hw] with f hf hk hw'
  intro z
  obtain ⟨x,y,hs',hxy⟩ := hw' z
  obtain ⟨hx,hy,h₁,h₂⟩ := hs'.bounds h hu hv
  have hS (m) (hm : m∈Icc a b) : PR.Solid (H s u v f z m) :=
    HG.body_solid hf.1 (scale_pos hf.1 hk.1) hk.2.1 z (MT.T_mem s (ha.trans_le hm.1))
  have hp := sub_pos.mpr (w_strict (s:=s) hk.2.1 (ha.trans_le hx.1)
    (h₁.trans_lt (h.hi.trans_le h₂)))
  have hq := mul_pos hf.2 (pow_pos hp 2)
  refine ⟨x,y,hs',div_nonneg (gap_nonneg (hS _ hx) (hS _ hy)) hq.le,(div_lt_iff₀ hq).mpr ?_⟩
  rw [← mul_assoc]
  exact hxy

end Planar.LA
