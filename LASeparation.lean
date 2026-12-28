import LAStar

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LA
open Dimension ND BP Ref CX JS JGTV
variable {s u v a b x y t l r c d e : ℝ} {z : Space 2} {f : Space 2 → ℝ}

theorem Star.bounds (h : Roots 2 s u v) (hu : a≤u) (hv : v≤b) (hw : Star u v a b x y) :
    x∈Icc a b ∧ y∈Icc a b ∧ x≤u ∧ v≤y := by
  rcases hw with ⟨hx,hx',rfl⟩|⟨rfl,hy,hy'⟩
  · exact ⟨⟨hx,hx'.trans (h.hi.le.trans hv)⟩,⟨hu.trans h.hi.le,hv⟩,hx',le_rfl⟩
  exact ⟨⟨hu,h.hi.le.trans hv⟩,⟨hu.trans (h.hi.le.trans hy),hy'⟩,le_rfl,hy⟩

theorem separation (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) :
    ∃ d>0, ∀ᶠ f in near 2 s, ∀ x y, 0<x → x≤u → v≤y →
      d ≤ (w s (offsetF s u v f) x-w s (offsetF s u v f) y)^2 := by
  have hw (x) (hx : 0<x) : Tendsto (fun f => w s (offsetF s u v f) x)
      (near 2 s) (𝓝 (w s 0 x)) := by
    exact ((offset_limit (by decide) hs h).const_add _).inv₀ (by simpa using (T_pos s hx).ne')
  have he := ((hw u h.lo).sub (hw v (h.lo.trans h.hi))).pow 2
  have hp := sub_pos.mpr (w_strict (s:=s) le_rfl h.lo h.hi)
  refine ⟨_,half_pos (pow_pos hp 2),?_⟩
  filter_upwards [he.eventually (eventually_gt_nhds (half_lt_self (pow_pos hp 2))),
    near_cross (by decide) hs h] with f hf hc
  intro x y hx hu hv
  have hm {x y : ℝ} (hp : 0<x) (hxy : x≤y) :
      w s (offsetF s u v f) y ≤ w s (offsetF s u v f) x := by
    rcases hxy.eq_or_lt with rfl|ht
    · rfl
    exact (w_strict hc.2.1 hp ht).le
  exact hf.le.trans (pow_le_pow_left₀ (sub_nonneg.mpr (hm h.lo h.hi.le))
    (sub_le_sub (hm hx hu) (hm (h.lo.trans h.hi) hv)) 2)

end Planar.LA
