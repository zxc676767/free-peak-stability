import QYRelated
import Minus87

/-! A reversed quantile recovers every interior value of the radius.
This also characterizes the genuine minimizers via their quantiles. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.QY
variable {q r H u t a c : ℝ} {f z D : ℝ → ℝ}

variable {E : ℝ → ℝ}

def reverseQ (D : ℝ → ℝ) (q u : ℝ) :=
  quantile ((piLaw q).map (Y D)) (1-u)

theorem quantile_eq_iff (hd : Radius D) (he : Radius E) (hq : 0 < q) :
    (∀ u ∈ Ioo (0:ℝ) 1, reverseQ D q u = reverseQ E q u) ↔
      ∀ t ∈ Ioo (0:ℝ) 1, D t = E t := by
  constructor
  · intro h t ht
    have hu : t^(q+1) ∈ Ioo (0:ℝ) 1 :=
      ⟨Real.rpow_pos_of_pos ht.1 _,Real.rpow_lt_one ht.1.le ht.2 (by positivity)⟩
    have e := h _ hu
    rw [reverseQ,reverseQ,quantile_radius hd hq hu,quantile_radius he hq hu,
      V_inverse hq ht.1,Y_eq D ht,Y_eq E ht] at e
    exact sub_right_injective (mul_right_cancel₀ ht.1.ne'
      ((div_eq_div_iff ht.1.ne' ht.1.ne').mp (sub_right_injective e)))
  · intro h u hu
    have ht := V_mem hq hu
    rw [reverseQ,reverseQ,quantile_radius hd hq hu,quantile_radius he hq hu,
      Y_eq D ht,Y_eq E ht,h _ ht]

theorem clipped_iff (hm : MinCandidate q r H a c) (hq : 0 < q)
    (hd : Radius D) (hp : Prescribed D q r H) :
    radiusW D q = radiusW (bent a c) q ↔
      ∀ u ∈ Ioo (0:ℝ) 1,
        reverseQ D q u = min 1 (max 0 ((c*a)*u^(Compare.alpha q-1) - (c-1))) := by
  rw [(hm.optimal hq hd hp).2,← quantile_eq_iff hd (bent_radius hm.knot hm.slope hm.cap) hq]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  rw [← clipped hm hq hu]
  rfl

open Geometry
variable {s : ℝ} {f : Plane → ℝ}

theorem density_clipped_iff (hs : 0 < s) (hq : 0 < q)
    (hh : 0 < H) (feasible : ∃ f, Admissible s q r H f) :
    ∃ a c, MinCandidate q r H a c ∧
      ∀ f, Admissible s q r H f →
        (IsLeast (attainableW s q r H) (radiusW (densityRadius s f) q) ↔
          ∀ u ∈ Ioo (0:ℝ) 1, reverseQ (densityRadius s f) q u =
            min 1 (max 0 ((c*a)*u^(Compare.alpha q-1) - (c-1)))) := by
  obtain ⟨g,hg⟩ := feasible
  obtain ⟨a,c,hm⟩ := minCandidate_exists_pos (hg.1.toShape_spec hs).radius_spec hg.2 hq hh
  have ha := minus_minimum hm hs hq
  refine ⟨a,c,hm,fun f hf => ?_⟩
  rw [← clipped_iff (D:=densityRadius s f) hm hq (hf.1.toShape_spec hs).radius_spec hf.2]
  exact ⟨fun h => h.unique ha, fun e => e.symm ▸ ha⟩

end Planar.QY

