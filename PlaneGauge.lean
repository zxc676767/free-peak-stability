import PlaneTower

/-! Boundary-centred gauges in dimension two. The empty family of
positive scales has gauge infinity. The zero dilation is never discarded. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.Geometry

def scales (K : Set Plane) (z x : Plane) := {a : ℝ | 0 < a ∧ x ∈ dilate K z a}

open Classical in
def radialGauge (K : Set Plane) (z x : Plane) : ℝ≥0∞ :=
  if (scales K z x).Nonempty then ENNReal.ofReal (sInf (scales K z x)) else ∞

def gaugeHeight (K : Set Plane) (z : Plane) (u c : ℝ) (x : Plane) : ℝ :=
  if radialGauge K z x ≤ 1 then min 1 (u+(1-(radialGauge K z x).toReal)/c) else 0

def gaugeCone (K : Set Plane) (z : Plane) (r : ℝ) (x : Plane) : ℝ :=
  min 1 ((1-radialGauge K z x).toReal/(1-r))

variable {K : Set Plane} {z x : Plane} {s u c r t : ℝ}

theorem radialGauge_translate (K : Set Plane) (z x : Plane) :
    radialGauge K z x = radialGauge ((fun y => y-z) '' K) 0 (x-z) := by
  have h : scales K z x = scales ((fun y => y-z) '' K) 0 (x-z) := by
    ext a
    constructor
    · rintro ⟨ha,y,hy,rfl⟩
      refine ⟨ha,_,⟨y,hy,rfl⟩,?_⟩
      ext <;> simp [hom] <;> ring
    · rintro ⟨ha,_,⟨y,hy,rfl⟩,he⟩
      refine ⟨ha,y,hy,?_⟩
      apply sub_left_injective (b := z)
      change hom z a y - z = x-z
      rw [← he]
      ext <;> simp [hom] <;> ring
  unfold radialGauge
  rw [h]

theorem radialGauge_le_iff (hk : Body K) (hz : z ∈ K) (hs : 0 ≤ s) :
    radialGauge K z x ≤ ENNReal.ofReal s ↔ x ∈ dilate K z s := by
  classical
  constructor
  · intro h
    by_cases hn : (scales K z x).Nonempty
    · rw [radialGauge,if_pos hn,ENNReal.ofReal_le_ofReal_iff hs] at h
      obtain ⟨v,hv⟩ := hn
      have hT := dilate_fibre hk.compact z x (T := Icc 0 v) isCompact_Icc continuous_id
      let T := {a : ℝ | a ∈ Icc 0 v ∧ x ∈ dilate K z a}
      have hne : T.Nonempty := ⟨v,⟨hv.1.le,le_rfl⟩,hv.2⟩
      have hc : IsCompact T := hT
      have hm := hc.sInf_mem hne
      have hl : sInf T ≤ sInf (scales K z x) := by
        apply le_csInf ⟨v,hv⟩
        intro a ha
        rcases le_total a v with he|he
        · exact csInf_le hc.bddBelow (show a ∈ T from ⟨⟨ha.1.le,he⟩,ha.2⟩)
        exact hm.1.2.trans he
      exact dilate_mono hk.convex hz hm.1.1 (hl.trans h) hm.2
    · rw [radialGauge,if_neg hn] at h
      exact (ENNReal.ofReal_ne_top (top_unique h)).elim
  · intro h
    have hm (a : ℝ) (ha : s < a) : a ∈ scales K z x :=
      ⟨hs.trans_lt ha,dilate_mono hk.convex hz hs ha.le h⟩
    have hn : (scales K z x).Nonempty := ⟨s+1,hm _ (by linarith)⟩
    rw [radialGauge,if_pos hn,ENNReal.ofReal_le_ofReal_iff hs]
    by_contra! hl
    obtain ⟨a,ha,hlt⟩ := exists_between hl
    have hb : BddBelow (scales K z x) := ⟨0,fun _ hu => hu.1.le⟩
    exact (not_le_of_gt hlt) (csInf_le hb (hm a ha))

theorem radialGauge_zero_iff (hk : Body K) (hz : z ∈ K) : radialGauge K z x = 0 ↔ x = z := by
  have h := radialGauge_le_iff (x := x) hk hz (show (0:ℝ) ≤ 0 by norm_num)
  simpa only [ENNReal.ofReal_zero,nonpos_iff_eq_zero,dilate_zero hk.nonempty,
    mem_singleton_iff] using h

theorem radialGauge_unit_iff (hk : Body K) (hz : z ∈ K) : radialGauge K z x ≤ 1 ↔ x ∈ K := by
  simpa only [ENNReal.ofReal_one,dilate_one] using radialGauge_le_iff (x := x) hk hz zero_le_one

theorem gaugeHeight_range (hu : 0 ≤ u) (hc : 0 < c) (K : Set Plane) (z x : Plane) :
    gaugeHeight K z u c x ∈ Icc (0:ℝ) 1 := by
  unfold gaugeHeight
  split_ifs with h
  · have hr : (radialGauge K z x).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top h).trans_eq ENNReal.toReal_one
    exact ⟨le_min zero_le_one (add_nonneg hu (div_nonneg (sub_nonneg.mpr hr) hc.le)),
      min_le_left _ _⟩
  exact left_mem_Icc.mpr zero_le_one

theorem gaugeHeight_level (hk : Body K) (hz : z ∈ K)
    (hu : u ∈ Ico (0:ℝ) 1) (hc : 0 < c) (hb : c*(1-u) ≤ 1)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    level (gaugeHeight K z u c) t = dilate K z (1-c*max (t-u) 0) := by
  have hm : max (t-u) 0 ≤ 1-u :=
    max_le (sub_le_sub_right ht.2 u) (sub_nonneg.mpr hu.2.le)
  have hr : 0 ≤ 1-c*max (t-u) 0 :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hm hc.le).trans hb)
  have hr' : 1-c*max (t-u) 0 ≤ 1 := sub_le_self _ (mul_nonneg hc.le (le_max_right _ _))
  ext x
  change t ≤ gaugeHeight K z u c x ↔ x ∈ dilate K z (1-c*max (t-u) 0)
  rw [← radialGauge_le_iff hk hz hr,gaugeHeight]
  split_ifs with hx
  · have hn := ne_top_of_le_ne_top ENNReal.one_ne_top hx
    have h₁ : (radialGauge K z x).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top hx).trans_eq ENNReal.toReal_one
    rw [← ENNReal.toReal_le_toReal hn ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hr,
      le_min_iff,and_iff_right ht.2,← sub_le_iff_le_add',le_div_iff₀ hc]
    rw [mul_max_of_nonneg _ _ hc.le,mul_zero, le_sub_comm (a := (radialGauge K z x).toReal), max_le_iff]
    constructor
    · intro e
      exact ⟨by linarith,by linarith⟩
    · intro e
      linarith [e.1]
  · exact iff_of_false (not_le_of_gt ht.1)
      (fun h => hx (h.trans (by simpa using ENNReal.ofReal_le_ofReal hr')))

theorem gaugeCone_eq_height (K : Set Plane) (z : Plane) (r : ℝ) :
    gaugeCone K z r = gaugeHeight K z 0 (1-r) := by
  funext x
  unfold gaugeCone gaugeHeight
  split_ifs with h
  · rw [ENNReal.toReal_sub_of_le h ENNReal.one_ne_top,ENNReal.toReal_one,zero_add]
  · rw [tsub_eq_zero_of_le (le_of_not_ge h),ENNReal.toReal_zero,zero_div,min_eq_right zero_le_one]


theorem levels_determine {f g : Plane → ℝ}
    (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) (hg : ∀ x, g x ∈ Icc (0:ℝ) 1)
    (he : ∀ t ∈ Ioc (0:ℝ) 1, level f t = level g t) : f = g := by
  funext x
  apply le_antisymm
  · rcases (hf x).1.eq_or_lt with hx|hx
    · rw [← hx]; exact (hg x).1
    change x ∈ level g (f x)
    rw [← he (f x) ⟨hx,(hf x).2⟩]
    exact le_refl (f x)
  · rcases (hg x).1.eq_or_lt with hx|hx
    · rw [← hx]; exact (hf x).1
    change x ∈ level f (g x)
    rw [he (g x) ⟨hx,(hg x).2⟩]
    exact le_refl (g x)

theorem gaugeHeight_iff {g : Plane → ℝ} (hg : Shape g) (hk : Body K) (hz : z ∈ K)
    (hu : u ∈ Ico (0:ℝ) 1) (hc : 0 < c) (hb : c*(1-u) ≤ 1) :
    g = gaugeHeight K z u c ↔
      ∀ t ∈ Ioc (0:ℝ) 1, level g t = dilate K z (1-c*max (t-u) 0) := by
  constructor
  · rintro rfl t ht
    exact gaugeHeight_level hk hz hu hc hb ht
  · intro h
    exact levels_determine (fun x => ⟨hg.nonneg x,hg.upper x⟩)
      (gaugeHeight_range hu.1 hc K z) (fun t ht =>
        (h t ht).trans (gaugeHeight_level hk hz hu hc hb ht).symm)

theorem gauge_radius (hu : u ∈ Ico (0:ℝ) 1) (hc : 0 < c) (hb : c*(1-u) ≤ 1) :
    Radius (bent u c) := by
  rcases hu.1.eq_or_lt with h|h
  · subst u
    have e : ∀ t ∈ Icc (0:ℝ) 1, (1-(1-(1-c))*t) = bent 0 c t := by
      intro t ht
      rw [bent,sub_zero,max_eq_left ht.1,sub_sub_cancel]
    have ha := affine_radius (r := 1-c) ⟨by linarith,by linarith⟩
    exact ⟨ha.concave.congr e,(e 0 (left_mem_Icc.mpr zero_le_one)).symm.trans ha.initial,
      ha.terminal.trans_eq (e 1 (right_mem_Icc.mpr zero_le_one)),fun t ht =>
      (e t ⟨ht.1.le,ht.2.le⟩).symm.trans_le (ha.upper t ht)⟩
  exact bent_radius ⟨h,hu.2⟩ hc hb

theorem gaugeHeight_shape (hk : Body K) (hz : z ∈ K)
    (hu : u ∈ Ico (0:ℝ) 1) (hc : 0 < c) (hb : c*(1-u) ≤ 1) :
    Shape (gaugeHeight K z u c) ∧ closure (positive (gaugeHeight K z u c)) = K ∧
      ∀ t ∈ Icc (0:ℝ) 1, radius (gaugeHeight K z u c) t = 1-c*max (t-u) 0 := by
  have hd := gauge_radius hu hc hb
  have hcont : Continuous (bent u c) := by unfold bent; fun_prop
  have hm : AntitoneOn (bent u c) (Icc (0:ℝ) 1) := by
    intro t _ v _ htv
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub_right htv u) le_rfl) hc.le) _
  have h := radial_tower hk hz hd hcont hm
  have he := (gaugeHeight_iff h.shape hk hz hu hc hb).mpr (fun _ ht => h.levels ht)
  rw [← he]
  refine ⟨h.shape,?_,radial_radius hk hz hd hcont hm⟩
  rw [h.support,hd.initial,dilate_one]

theorem gaugeCone_iff {g : Plane → ℝ} (hg : Shape g) (hk : Body K) (hz : z ∈ K)
    (hr : r ∈ Ico (0:ℝ) 1) :
    g = gaugeCone K z r ↔
      ∀ t ∈ Ioc (0:ℝ) 1, level g t = dilate K z (1-(1-r)*t) := by
  rw [gaugeCone_eq_height, gaugeHeight_iff hg hk hz
    (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩) (sub_pos.mpr hr.2)
    (by linarith [hr.1])]
  exact forall_congr' fun _ => forall_congr' fun ht => by rw [sub_zero,max_eq_left ht.1.le]

theorem gaugeCone_shape (hk : Body K) (hz : z ∈ K) (hr : r ∈ Ico (0:ℝ) 1) :
    Shape (gaugeCone K z r) ∧ closure (positive (gaugeCone K z r)) = K ∧
      (∀ t ∈ Icc (0:ℝ) 1, radius (gaugeCone K z r) t = 1-(1-r)*t) ∧
      level (gaugeCone K z r) 1 = dilate K z r := by
  have hu : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
  have hc := sub_pos.mpr hr.2
  have hb : (1-r)*(1-0) ≤ 1 := by linarith [hr.1]
  obtain ⟨h,hk',hd⟩ := gaugeHeight_shape hk hz hu hc hb
  rw [gaugeCone_eq_height]
  refine ⟨h,hk',fun t ht => ?_,?_⟩
  · rw [hd t ht,sub_zero,max_eq_left ht.1]
  rw [gaugeHeight_level hk hz hu hc hb (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩),
    sub_zero,max_eq_left zero_le_one,mul_one,sub_sub_cancel]

theorem gaugeCone_single_peak (hk : Body K) (hz : z ∈ K) :
    level (gaugeCone K z 0) 1 = {z} := by
  rw [(gaugeCone_shape hk hz (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)).2.2.2,
    dilate_zero hk.nonempty]

end Planar.Geometry

