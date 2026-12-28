import NARoot
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NA
open Dimension ND Ref JS HG HI
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

theorem extrapolate_bound (hn : 0<n) (hf : Law s f)
    (ha : PR.Solid A) (hb : PR.Solid B) (hc : IsCompact C) (vc : Convex ℝ C)
    (he : level f y ⊆ C) (hy : 0<y)
    (hr : r ∈ Icc (0:ℝ) 1) (hr' : 0<r)
    (hm : C ⊆ erosion A B r) {k : ℝ}
    (hk : r*k+(1-r)*rad f B=rad f A) : rad f C ≤ k := by
  have hp := (hf.vol_pos hy).trans_le (measureReal_mono he hc.measure_lt_top.ne)
  have hd := rad_bm hn hf (show PR.Solid C from ⟨hc,vc,hp⟩) hb ha.compact ha.convex hr
    (fun _ hx => hm hx)
  exact le_of_mul_le_mul_left (by linarith) hr'

def prediction (s u v : ℝ) (f : Space n → ℝ) :=
  family s u v (level f u) (level f v)

theorem order (hn : 0<n) (hf : Law s f)
    (h : Cross s u v (profile s f) (secant s u v f)) (hy : 0<y) :
    (level f y ⊆ prediction s u v f y ∧ rad f (prediction s u v f y) ≤ secant s u v f y) ∨
    (prediction s u v f y ⊆ level f y ∧ secant s u v f y ≤ rad f (prediction s u v f y)) := by
  let t := frac s u v y
  have hv := h.left.trans h.right
  have ha := PR.level_solid hf h.left
  have hb := PR.level_solid hf hv
  have hu := (rad_profile s f u).trans h.lo
  have hw := (rad_profile s f v).trans h.hi
  have hc := bridge_compact ha hb t
  have vc := bridge_convex ha hb t
  have he : t*T s v+(1-t)*T s u=T s y := chord_id h.right _
  have hd : t*rad f (level f v)+(1-t)*rad f (level f u)=secant s u v f y := by
    rw [hu,hw];exact chord_model h.right _ _
  unfold prediction family
  rw [if_pos hy]
  by_cases ht : t<0
  · left
    have hyu : y≤u := by
      by_contra! h'
      exact ht.not_le (div_nonneg (sub_nonneg.mpr (T_strict s h').le)
        (sub_pos.mpr (T_strict s h.right)).le)
    have hr : 1<1-t := by linarith
    have h' := inv_range hr
    have hi : level f y ⊆ bridge (level f u) (level f v) t := by
      intro p hp
      rw [bridge,if_pos ht]
      refine ⟨PR.nested hf hyu hp,?_⟩
      exact hf.level_mix h'.1 (sub_nonneg.mpr h'.2) (by ring)
        (extrapolate hr (by linarith only [he])) p hp
    refine ⟨hi,extrapolate_bound hn hf ha hb hc vc hi hy h'
      (inv_pos.mpr (by linarith)) ?_ (extrapolate hr (by linarith only [hd]))⟩
    rw [bridge,if_pos ht]
    exact inter_subset_right
  by_cases ht' : 1<t
  · left
    have hr := inv_range ht'
    have hi : level f y ⊆ bridge (level f u) (level f v) t := by
      rw [bridge,if_neg ht,if_pos ht']
      exact fun p hp => hf.level_mix hr.1 (sub_nonneg.mpr hr.2) (by ring)
        (extrapolate ht' he) p hp
    refine ⟨hi,extrapolate_bound hn hf hb ha hc vc hi hy hr
      (inv_pos.mpr (by linarith)) ?_ (extrapolate ht' hd)⟩
    rw [bridge,if_neg ht,if_pos ht']
  right
  have hr : t ∈ Icc (0:ℝ) 1 := ⟨le_of_not_gt ht,le_of_not_gt ht'⟩
  have hi : bridge (level f u) (level f v) t = mix (level f v) (level f u) t := by
    rw [bridge,if_neg ht,if_neg ht']
  constructor
  · rw [show frac s u v y = t from rfl,hi]
    rintro _ ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
    exact hf.level_mix hr.1 (sub_nonneg.mpr hr.2) (by ring) he p hp q hq
  · rw [←hd]
    refine rad_bm hn hf hb ha hc vc hr ?_
    rw [hi]
    exact fun _ hp _ hq => Set.add_mem_add (Set.smul_mem_smul_set hp) (Set.smul_mem_smul_set hq)
end Planar.NA
