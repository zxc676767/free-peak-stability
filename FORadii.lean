import FOCoord

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FO
open Dimension ND BP BL Ref
variable {f g : Space 1 → ℝ} {x z : Space 1} {m a b c u v t y : ℝ}

def coords (f : Space 1 → ℝ) (y : ℝ) := X '' level f y
def lo (f : Space 1 → ℝ) (y : ℝ) := sInf (coords f y)
def hi (f : Space 1 → ℝ) (y : ℝ) := sSup (coords f y)
def left (f : Space 1 → ℝ) (z : Space 1) (y : ℝ) := M f * (X z - lo f y)
def right (f : Space 1 → ℝ) (z : Space 1) (y : ℝ) := M f * (hi f y - X z)

theorem compact (h : Law 0 f) (y : ℝ) : IsCompact (coords f y) :=
  (h.level_compact y).image X.continuous

theorem mode (h : Law 0 f) (hz : f z = M f) (hy : 0 < y) :
    X z ∈ coords f y := ⟨z,mode_level hz h hy.le,rfl⟩

theorem ends (h : Law 0 f) (hy : 0 < y) : lo f y ∈ coords f y ∧ hi f y ∈ coords f y := by
  obtain ⟨w,hw⟩ := h.attained
  have hn : (coords f y).Nonempty := ⟨_,mode h hw hy⟩
  exact ⟨(compact h y).sInf_mem hn,(compact h y).sSup_mem hn⟩

theorem lower (h : Law 0 f) (ht : t ∈ coords f y) : lo f y ≤ t :=
  csInf_le (compact h y).bddBelow ht

theorem upper (h : Law 0 f) (ht : t ∈ coords f y) : t ≤ hi f y :=
  le_csSup (compact h y).bddAbove ht

theorem coords_le (h : Law 0 f) (htu : t ≤ u) : coords f t ⊆ coords f u :=
  image_mono (PR.nested h htu)

theorem mix (h : Law 0 f) (hu : u ∈ coords f t) (hv : v ∈ coords f y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : a*u+b*v ∈ coords f (a*t+b*y) := by
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨w,hw,rfl⟩ := hv
  exact ⟨_,h.level_mix ha hb hab (by simp [T]) x hx w hw,
    by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]⟩

theorem left_adm (h : Law 0 f) (hz : f z = M f) : MT.Adm (Ioi 0) (left f z) := by
  refine ⟨fun _ hy => mul_nonneg h.M_eq.1.le (sub_nonneg.mpr (lower h (mode h hz hy))),?_,
    convex_Ioi _,?_⟩
  · intro t ht y _ hty
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (lower h (coords_le h hty (ends h ht).1)) _) h.M_eq.1.le
  intro t ht y hy a b ha hb hab
  have hh := lower h (mix h (ends h ht).1 (ends h hy).1 ha hb hab)
  simp only [left,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hh h.M_eq.1.le,
    congrArg (fun w => M f*X z*w) hab]

theorem right_adm (h : Law 0 f) (hz : f z = M f) : MT.Adm (Ioi 0) (right f z) := by
  refine ⟨fun _ hy => mul_nonneg h.M_eq.1.le (sub_nonneg.mpr (upper h (mode h hz hy))),?_,
    convex_Ioi _,?_⟩
  · intro t ht y _ hty
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right
      (upper h (coords_le h hty (ends h ht).2)) _) h.M_eq.1.le
  intro t ht y hy a b ha hb hab
  have hh := upper h (mix h (ends h ht).2 (ends h hy).2 ha hb hab)
  simp only [right,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hh h.M_eq.1.le,
    congrArg (fun w => M f*X z*w) hab]

theorem band_level (h : Law 0 f) (z : Space 1) (hy : 0 < y) :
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

theorem sum_radius (h : Law 0 f) (hz : f z = M f) (hy : 0 < y) :
    left f z y + right f z y = BP.radius 0 f y := by
  have hh := radius_power h one_pos y
  rw [pow_one,K,time,if_pos rfl,band_level h z hy,
    band_vol z h.M_eq.1 ((left_adm h hz).nn _ hy) ((right_adm h hz).nn _ hy)] at hh
  exact hh.symm

end Planar.FO
