import FOCoord
import FORadii
import MTWeight

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FSO
open FO Dimension ND BP BL Ref
variable {f g : Space 1 → ℝ} {x z : Space 1} {s m a b c u v t y : ℝ}
theorem compact (h : Law s f) (y : ℝ) : IsCompact (coords f y) :=
  (h.level_compact y).image X.continuous

theorem mode (h : Law s f) (hz : f z = M f) (hy : 0 < y) :
    X z ∈ coords f y := ⟨z,mode_level hz h hy.le,rfl⟩

theorem ends (h : Law s f) (hy : 0 < y) : lo f y ∈ coords f y ∧ hi f y ∈ coords f y := by
  obtain ⟨w,hw⟩ := h.attained
  have hn : (coords f y).Nonempty := ⟨_,mode h hw hy⟩
  exact ⟨(compact h y).sInf_mem hn,(compact h y).sSup_mem hn⟩

theorem lower (h : Law s f) (ht : t ∈ coords f y) : lo f y ≤ t :=
  csInf_le (compact h y).bddBelow ht

theorem upper (h : Law s f) (ht : t ∈ coords f y) : t ≤ hi f y :=
  le_csSup (compact h y).bddAbove ht

theorem coords_le (h : Law s f) (htu : t ≤ u) : coords f t ⊆ coords f u :=
  image_mono (PR.nested h htu)

theorem mix (h : Law s f) (ht : t ∈ interval s) (hy : y ∈ interval s) (hu : u ∈ coords f (time s t)) (hv : v ∈ coords f (time s y))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : a*u+b*v ∈ coords f (time s (a*t+b*y)) := by
  have hs : a*t+b*y ∈ interval s := (MT.domain s).convex ht hy ha hb hab
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨w,hw,rfl⟩ := hv
  exact ⟨_,h.level_mix ha hb hab (by rw [T_time ht,T_time hy,T_time hs]) x hx w hw,
    by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]⟩

theorem left_adm (h : Law s f) (hz : f z = M f) : MT.Adm (interval s) (left f z ∘ time s) := by
  refine ⟨fun _ hy => mul_nonneg h.M_eq.1.le (sub_nonneg.mpr (lower h (mode h hz (MT.time_pos hy)))),?_,
    (MT.domain s).convex,?_⟩
  · intro t ht y hy hty
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (lower h (coords_le h ((MT.time_strict s).monotoneOn ht hy hty) (ends h (MT.time_pos ht)).1)) _) h.M_eq.1.le
  intro t ht y hy a b ha hb hab
  have hh := lower h (mix h ht hy (ends h (MT.time_pos ht)).1 (ends h (MT.time_pos hy)).1 ha hb hab)
  simp only [Function.comp_apply,left,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hh h.M_eq.1.le,
    congrArg (fun w => M f*X z*w) hab]

theorem right_adm (h : Law s f) (hz : f z = M f) : MT.Adm (interval s) (right f z ∘ time s) := by
  refine ⟨fun _ hy => mul_nonneg h.M_eq.1.le (sub_nonneg.mpr (upper h (mode h hz (MT.time_pos hy)))),?_,
    (MT.domain s).convex,?_⟩
  · intro t ht y hy hty
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right
      (upper h (coords_le h ((MT.time_strict s).monotoneOn ht hy hty) (ends h (MT.time_pos ht)).2)) _) h.M_eq.1.le
  intro t ht y hy a b ha hb hab
  have hh := upper h (mix h ht hy (ends h (MT.time_pos ht)).2 (ends h (MT.time_pos hy)).2 ha hb hab)
  simp only [Function.comp_apply,right,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hh h.M_eq.1.le,
    congrArg (fun w => M f*X z*w) hab]

theorem band_level (h : Law s f) (z : Space 1) (hy : 0 < y) :
    level f y = band z (M f) (left f z y) (right f z y) := by
  have hc : Convex ℝ (coords f y) := (h.level_convex y).linear_image X.toLinearMap
  rw [band,left,right,mul_div_cancel_left₀ _ h.M_eq.1.ne',mul_div_cancel_left₀ _ h.M_eq.1.ne',
    sub_sub_cancel,add_sub_cancel]
  ext x
  rw [mem_box]
  constructor
  · intro hx
    have hx' : X x ∈ coords f y := ⟨_,hx,rfl⟩
    exact ⟨lower h hx',upper h hx'⟩
  intro hx
  have hi' : X x ∈ coords f y := hc.ordConnected.out (ends h hy).1 (ends h hy).2 hx
  obtain ⟨v,hv,he⟩ := hi'
  have hvx : v=x := by simpa using congrArg point he
  exact hvx ▸ hv

theorem sum_radius (h : Law s f) (hz : f z = M f) (hy : y ∈ interval s) :
    left f z (time s y) + right f z (time s y) = BP.radius s f y := by
  have hh := radius_power h one_pos y
  rw [pow_one,K,band_level h z (MT.time_pos hy),
    band_vol (a:=left f z (time s y)) (b:=right f z (time s y)) z h.M_eq.1 ((left_adm h hz).nn _ hy) ((right_adm h hz).nn _ hy)] at hh
  exact hh.symm

end Planar.FSO
