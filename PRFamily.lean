import PRAffine
import PRModel

/-! Extending a center determined by a pair of positive levels to the
whole affine interval, including points outside the determining pair. -/
noncomputable section
open MeasureTheory Set
namespace Planar.PR
open Dimension ND Ref BP
variable {n : ℕ} {s c x y t : ℝ} {f : Space n → ℝ} {J : Set ℝ} {z : Space n}

theorem AffineRange.interior (h : AffineRange s c f J)
    (hy : y ∈ J) (ht : t ∈ J) (hxt : x < t) (hty : t < y)
    (he : level f x = dilate (level f y) z (BP.high s c x / BP.high s c y)) :
    level f t = dilate (level f y) z (BP.high s c t / BP.high s c y) := by
  obtain ⟨a,b,ha,hb,hw,_,hm⟩ := CX.chord_weights (s:=s) (d:=0) hxt hty
  have hw' := radial_weight hw hm (h.radius _ hy)
  refine (h.body ht).eq_of_subset (dilate_compact (h.body hy).compact _ _) ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    have hh : hom z (BP.high s c x / BP.high s c y) v ∈ level f x := by
      rw [he]
      exact mem_image_of_mem _ hv
    have e : hom z (BP.high s c t / BP.high s c y) v =
        a • hom z (BP.high s c x / BP.high s c y) v + b • v := by
      rw [← hw']
      ext i
      simp [hom]
      linear_combination -z i * hw
    rw [e]
    exact h.law.level_mix ha.le hb.le hw hm _ hh _ hv
  · change _ ≤ area _
    rw [area_dilate _ _ (h.ratio ht hy hty).1.le]
    exact (h.vol ht hy).le

theorem AffineRange.global (h : AffineRange s c f J) (hn : 0 < n)
    (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y)
    (he : level f x = dilate (level f y) z (BP.high s c x / BP.high s c y))
    (ht : t ∈ J) :
    level f t = dilate (level f y) z (BP.high s c t / BP.high s c y) := by
  have hr := h.ratio hx hy hxy
  have hu {w} (eh : level f x = dilate (level f y) w (BP.high s c x / BP.high s c y)) :
      z = w := (h.body hy).center_unique ⟨hr.1.le,hr.2⟩ (he.symm.trans eh)
  rcases lt_trichotomy t x with htx|rfl|hxt
  · obtain ⟨w,hw⟩ := h.pair hn ht hy (htx.trans hxy)
    rw [hu (h.interior hy hx htx hxy hw)]
    exact hw
  · exact he
  rcases lt_trichotomy t y with hty|rfl|hyt
  · exact h.interior hy ht hxt hty he
  · rw [div_self (h.radius _ ht).ne',dilate_one]
  obtain ⟨w,hw⟩ := h.pair hn hx ht hxt
  have hw' := h.interior ht hy hxy hyt hw
  have eh : level f x = dilate (level f y) w (BP.high s c x / BP.high s c y) := by
    rw [hw',dilate_comp,div_mul_div_cancel₀ (h.radius _ hy).ne']
    exact hw
  rw [hu eh,hw',dilate_comp,div_mul_div_cancel₀ (h.radius _ hy).ne',
    div_self (h.radius _ ht).ne',dilate_one]

theorem AffineRange.model (h : AffineRange s c f J) (hn : 0 < n) (hnj : J.Nonempty) :
    Model (level f) J (BP.high s c) := by
  by_cases hp : J.Nontrivial
  · obtain ⟨x,hx,y,hy,hxy⟩ := hp.exists_lt
    obtain ⟨z,hz⟩ := h.pair hn hx hy hxy
    have hj := (h.body hy).center_mem (h.ratio hx hy hxy).2
      (by rw [← hz]; exact nested h.law hxy.le)
    exact model_of_dilates (h.body hy) hj (h.radius _ hy)
      (fun _ ht => h.global hn hx hy hxy hz ht)
  obtain ⟨y,hy⟩ := hnj
  obtain ⟨z,hz⟩ := (h.body hy).nonempty
  refine model_of_dilates (h.body hy) hz (h.radius _ hy) ?_
  intro x hx
  have e : x = y := Classical.byContradiction fun hxy => hp ⟨x,hx,y,hy,hxy⟩
  rw [e,div_self (h.radius _ hy).ne',dilate_one]

end Planar.PR
