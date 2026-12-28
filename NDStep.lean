import NDMix
import NDLayers

/-! Integrate the length bounds on all relative levels, then apply
the scalar inequality to close the induction. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND

open Dimension
variable {n : ℕ} {A B C : Set (Split n)} {u v a b : ℝ}

theorem layer_mix (hn : 0 < n) (ih : Bound n (Space n))
    (ha : IsCompact A) (hb : IsCompact B) (hc : IsCompact C)
    (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C)
    (ea : 0 ≤ a) (eb : 0 ≤ b) (e : a+b=1)
    (hm : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C)
    (hu : 0 < u) (hv : 0 < v) (eu : u^n = peak A) (ev : v^n = peak B) :
    a * (volume.real A / u^n) + b * (volume.real B / v^n) ≤
      volume.real C / (a*u+b*v)^n := by
  have hw := weight_pos hu hv ea eb e
  have hp : 0 < peak A := eu ▸ pow_pos hu n
  have hq : 0 < peak B := ev ▸ pow_pos hv n
  have h₁ := (layers ha hp).1.const_mul a
  have h₂ := (layers hb hq).1.const_mul b
  rw [eu,ev,← layer_eq ha hp,← layer_eq hb hq,← integral_const_mul,← integral_const_mul,
    ← integral_add h₁ h₂]
  refine le_trans ?_ (layer_bound hc (pow_pos hw n))
  apply integral_mono_ae (h₁.add h₂) (layers hc (pow_pos hw n)).1
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have fa := super_bounded (K:=A) hp ht.1
  have fb := super_bounded (K:=B) hq ht.1
  have fc := super_bounded (K:=C) (pow_pos hw n) ht.1
  have ca := ha.image continuous_fst
  have cb := hb.image continuous_fst
  have cc := hc.image continuous_fst
  refine line_width (super_nonempty hp ht.2) (super_nonempty hq ht.2)
    (ca.bddBelow.mono fa) (ca.bddAbove.mono fa)
    (cb.bddBelow.mono fb) (cb.bddAbove.mono fb)
    (cc.bddBelow.mono fc) (cc.bddAbove.mono fc)
    (super_convex hn ih hc vc hw ht.1) ea eb ?_
  intro x hx y hy
  rw [← eu] at hx
  rw [← ev] at hy
  exact mix_super hn ih ha hb hc va vb vc ea eb e hm hu hv ht.1 hx hy

theorem step (hn : 0 < n) (ih : Bound n (Space n)) : Bound (n+1) (Split n) := by
  intro A B C ha hb hc va vb vc pa pb a b ea eb e hm
  have hp := peak_pos ha pa
  have hq := peak_pos hb pb
  have hu := Real.rpow_pos_of_pos hp ((n:ℝ)⁻¹)
  have hv := Real.rpow_pos_of_pos hq ((n:ℝ)⁻¹)
  have h := layer_mix hn ih ha hb hc va vb vc ea eb e hm hu hv
    (Real.rpow_inv_natCast_pow hp.le hn.ne') (Real.rpow_inv_natCast_pow hq.le hn.ne')
  exact final_root n hu hv ea eb e pa.le pb.le measureReal_nonneg h

end Planar.ND