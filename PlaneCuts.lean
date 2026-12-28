import PlaneArea
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Equal-area cuts of two extremizing bodies have equal widths. Hence their
first-coordinate projection measures agree after aligning the lower endpoints. -/

noncomputable section
open MeasureTheory Set Filter
namespace Planar.Geometry

def below (K : Set Plane) (x : ℝ) := K ∩ {p | p.1 ≤ x}
def above (K : Set Plane) (x : ℝ) := K ∩ {p | x ≤ p.1}

variable {K L S : Set Plane} {x y a b c : ℝ}

theorem below_compact (h : IsCompact K) (x : ℝ) : IsCompact (below K x) :=
  h.inter_right (isClosed_le continuous_fst continuous_const)

theorem above_compact (h : IsCompact K) (x : ℝ) : IsCompact (above K x) :=
  h.inter_right (isClosed_le continuous_const continuous_fst)

theorem below_convex (h : Convex ℝ K) (x : ℝ) : Convex ℝ (below K x) :=
  h.inter (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear x)

theorem above_convex (h : Convex ℝ K) (x : ℝ) : Convex ℝ (above K x) :=
  h.inter (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear x)

theorem area_below (h : IsCompact K) (x : ℝ) :
    area (below K x) = ∫ t in Iic x, height K t := by
  have e : height (below K x) = (Iic x).indicator (height K) := by
    ext t
    by_cases ht : t ≤ x
    · have he : fiber (below K x) t = fiber K t := by
        ext u
        simp [fiber,below,ht]
      simp [indicator,height,ht,he]
    · have he : fiber (below K x) t = ∅ := by
        ext u
        simp [fiber,below,ht]
      simp [indicator,height,ht,he]
  rw [← (height_integral (below_compact h x)).2,e,integral_indicator measurableSet_Iic]

theorem area_cut (h : IsCompact K) (x : ℝ) :
    area (below K x) + area (above K x) = area K := by
  have e : height (above K x) = (Ici x).indicator (height K) := by
    ext t
    by_cases ht : x ≤ t
    · have he : fiber (above K x) t = fiber K t := by
        ext u
        simp [fiber,above,ht]
      simp [indicator,height,ht,he]
    · have he : fiber (above K x) t = ∅ := by
        ext u
        simp [fiber,above,ht]
      simp [indicator,height,ht,he]
  have hi := (height_integral h).1
  rw [area_below h,← (height_integral (above_compact h x)).2,e,
    integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
    intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn,(height_integral h).2]

theorem Body.cut (h : Body K) (hc : 0 ≤ c) (hc' : c ≤ area K) :
    ∃ x ∈ Icc (left K) (right K), area (below K x) = c := by
  have hi := (height_integral h.compact).1
  have hl : (∫ t in Iic (left K), height K t) = 0 := by
    rw [integral_Iic_eq_integral_Iio]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have e : fiber K t = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨y,hy⟩ =>
      not_le_of_gt ht (h.fst_mem (show (t,y) ∈ K from hy)).1
    rw [height,e,measureReal_empty]
  have hc'' : c ∈ Icc (∫ t in left K..left K, height K t)
      (∫ t in left K..right K, height K t) := by
    rw [intervalIntegral.integral_same,h.area_eq]
    exact ⟨hc,hc'⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (sub_pos.mp h.width_pos).le
    (hi.continuous_primitive (left K)).continuousOn hc''
  refine ⟨x,hx,?_⟩
  change (∫ t in left K..x, height K t) = c at he
  rw [area_below h.compact,← he,← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn
    hi.integrableOn,hl,sub_zero]

private theorem cut_width (h : Body K) (hx : x ∈ Icc (left K) (right K))
    (h' : Body (below K x)) : width (below K x) = x - left K := by
  have hl : left (below K x) = left K := by
    obtain ⟨u,hu,he⟩ := h.left_mem
    obtain ⟨v,hv,hf⟩ := h'.left_mem
    refine le_antisymm ?_ ?_
    · exact (h'.fst_mem (show u ∈ below K x from ⟨hu,he.trans_le hx.1⟩)).1.trans_eq he
    · exact (h.fst_mem hv.1).1.trans_eq hf
  have hr : right (below K x) = x := by
    obtain ⟨u,hu,he⟩ := h'.right_mem
    obtain ⟨v,hv,hf⟩ := (show x ∈ Prod.fst '' K by rw [h.projection]; exact hx)
    refine le_antisymm ?_ ?_
    · rw [← he]; exact hu.2
    · exact hf.symm.trans_le (h'.fst_mem (show v ∈ below K x from ⟨hv,hf.le⟩)).2
  rw [width,hl,hr]

private theorem matched_width (hk : Body K) (hl : Body L) (hc : IsCompact S)
    (hv : Convex ℝ S) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hm : Mix a b K L S)
    (he : area K = area L) (hs : area S ≤ area K)
    (hx : x ∈ Icc (left K) (right K)) (hy : y ∈ Icc (left L) (right L))
    (hc0 : 0 < c) (hc1 : c < area K) (hkc : area (below K x) = c)
    (hlc : area (below L y) = c) : x-left K = y-left L := by
  have hx' := area_cut hk.compact x
  have hy' := area_cut hl.compact y
  have hu : Body (below K x) := ⟨below_compact hk.compact _,below_convex hk.convex _,
    by linarith only [hc0,hkc]⟩
  have hv' : Body (below L y) := ⟨below_compact hl.compact _,below_convex hl.convex _,
    by linarith only [hc0,hlc]⟩
  have hu' : Body (above K x) := ⟨above_compact hk.compact _,above_convex hk.convex _,
    by linarith only [hc1,hkc,hx']⟩
  have hw' : Body (above L y) := ⟨above_compact hl.compact _,above_convex hl.convex _,
    by linarith only [hc1,hlc,hy',he]⟩
  have hlow : Mix a b (below K x) (below L y) (below S (a*x+b*y)) := by
    intro u u' v v'
    exact ⟨hm u u'.1 v v'.1,add_le_add (mul_le_mul_of_nonneg_left u'.2 ha.le)
      (mul_le_mul_of_nonneg_left v'.2 hb.le)⟩
  have hhigh : Mix a b (above K x) (above L y) (above S (a*x+b*y)) := by
    intro u u' v v'
    exact ⟨hm u u'.1 v v'.1,add_le_add (mul_le_mul_of_nonneg_left u'.2 ha.le)
      (mul_le_mul_of_nonneg_left v'.2 hb.le)⟩
  have hhigh' := (equal_area_bound hu' hw' (above_compact hc _) (above_convex hv _)
    ha hb hab hhigh (by linarith only [he,hkc,hlc,hx',hy'])).1
  have hw := (equal_area_bound hu hv' (below_compact hc _) (below_convex hv _)
    ha hb hab hlow (hkc.trans hlc.symm)).2
      (by linarith only [hs,hhigh',hx',area_cut hc (a*x+b*y)])
  rwa [cut_width hk hx hu,cut_width hl hy hv'] at hw

private theorem area_below_mono (h : IsCompact K) (hxy : x ≤ y) :
    area (below K x) ≤ area (below K y) :=
  measureReal_mono (fun _ hp => ⟨hp.1,le_trans hp.2 hxy⟩) (below_compact h _).measure_lt_top.ne

private theorem cum_le (hk : Body K) (hl : Body L) (hc : IsCompact S)
    (hv : Convex ℝ S) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hm : Mix a b K L S)
    (he : area K = area L) (hs : area S ≤ area K) (t : ℝ) :
    area (below K (t+left K)) ≤ area (below L (t+left L)) := by
  by_contra! h
  obtain ⟨c,hc₁,hc₂⟩ := exists_between h
  have h0 : 0 < c := lt_of_le_of_lt measureReal_nonneg hc₁
  have h1 : c < area K := hc₂.trans_le (measureReal_mono inter_subset_left
    hk.compact.measure_lt_top.ne)
  obtain ⟨x,hx,hkc⟩ := hk.cut h0.le h1.le
  obtain ⟨y,hy,hlc⟩ := hl.cut h0.le (h1.le.trans_eq he)
  have e := matched_width hk hl hc hv ha hb hab hm he hs hx hy h0 h1 hkc hlc
  have hx' : x < t+left K := by
    by_contra! hn
    exact not_le_of_gt hc₂ ((area_below_mono hk.compact hn).trans_eq hkc)
  have hy' : t+left L < y := by
    by_contra! hn
    exact not_le_of_gt hc₁ (hlc.symm.trans_le (area_below_mono hl.compact hn))
  linarith only [e,hx',hy']

theorem cut_rigidity (hk : Body K) (hl : Body L) (hc : IsCompact S)
    (hv : Convex ℝ S) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hm : Mix a b K L S)
    (he : area K = area L) (hs : area S ≤ area K) (t : ℝ) :
    area (below K (t+left K)) = area (below L (t+left L)) := by
  have hm' : Mix b a L K S := fun y hy x hx => by rw [add_comm]; exact hm x hx y hy
  exact le_antisymm (cum_le hk hl hc hv ha hb hab hm he hs t)
    (cum_le hl hk hc hv hb ha ((add_comm _ _).trans hab) hm' he.symm (hs.trans_eq he) t)

end Planar.Geometry
