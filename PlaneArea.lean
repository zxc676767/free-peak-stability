import Shared
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! Planar Brunn–Minkowski by vertical sections, including the width
constraint in the equality case. No convex-geometric inequality is assumed. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Geometry

abbrev Plane := ℝ × ℝ
def area (K : Set Plane) : ℝ := volume.real K
structure Body (K : Set Plane) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  pos : 0 < area K

def Mix (a b : ℝ) (K L S : Set Plane) : Prop :=
  ∀ x ∈ K, ∀ y ∈ L, a • x + b • y ∈ S

def left (K : Set Plane) := sInf (Prod.fst '' K)
def right (K : Set Plane) := sSup (Prod.fst '' K)
def width (K : Set Plane) := right K - left K
def fiber (K : Set Plane) (t : ℝ) : Set ℝ := {u | (t,u) ∈ K}
def height (K : Set Plane) (t : ℝ) := volume.real (fiber K t)

variable {K L S : Set Plane} {a b x y : ℝ}

theorem Body.nonempty (h : Body K) : K.Nonempty := by
  by_contra hn
  have hp := h.pos
  simp [area,not_nonempty_iff_eq_empty.mp hn] at hp

theorem Body.left_mem (h : Body K) : left K ∈ Prod.fst '' K :=
  (h.compact.image continuous_fst).sInf_mem (h.nonempty.image _)

theorem Body.right_mem (h : Body K) : right K ∈ Prod.fst '' K :=
  (h.compact.image continuous_fst).sSup_mem (h.nonempty.image _)

theorem Body.projection (h : Body K) : Prod.fst '' K = Icc (left K) (right K) := by
  apply Subset.antisymm
  · intro x hx
    have hc := h.compact.image continuous_fst
    exact ⟨csInf_le hc.bddBelow hx, le_csSup hc.bddAbove hx⟩
  · have hv : Convex ℝ (Prod.fst '' K) := h.convex.linear_image (LinearMap.fst ℝ ℝ ℝ)
    exact hv.ordConnected.out h.left_mem h.right_mem

theorem Body.fst_mem (h : Body K) {p : Plane} (hp : p ∈ K) :
    p.1 ∈ Icc (left K) (right K) := h.projection ▸ (mem_image_of_mem Prod.fst hp)

theorem fiber_compact (h : IsCompact K) (x : ℝ) : IsCompact (fiber K x) := by
  have e : fiber K x = Prod.snd '' (K ∩ Prod.fst ⁻¹' {x}) := by
    ext y
    constructor
    · intro hy
      exact ⟨(x,y),⟨hy,rfl⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,⟨hp,he⟩,rfl⟩
      change u = x at he
      subst u
      exact hp
  rw [e]
  exact (h.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd

theorem fiber_convex (h : Convex ℝ K) (x : ℝ) : Convex ℝ (fiber K x) := by
  intro u hu v hv a b ha hb hab
  have hp := h (show (x,u) ∈ K from hu) (show (x,v) ∈ K from hv) ha hb hab
  change (a*x+b*x,a*u+b*v) ∈ K at hp
  rw [← add_mul,hab,one_mul] at hp
  exact hp

theorem height_integral (h : IsCompact K) :
    Integrable (height K) ∧ (∫ x, height K x) = area K := by
  let f := K.indicator (fun _ => (1:ℝ))
  have hi : Integrable f ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff h.measurableSet).mpr
      (integrableOn_const.mpr (Or.inr h.measure_lt_top))
  have e : height K = fun x => ∫ y, f (x,y) := by
    ext x
    have hf : (fun y => f (x,y)) = (fiber K x).indicator (fun _ => (1:ℝ)) := by
      ext y
      simp [f,indicator,fiber]
    rw [hf,integral_indicator_const _ (fiber_compact h x).measurableSet,smul_eq_mul,mul_one]
    rfl
  rw [e]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod _ hi]
  unfold f
  rw [integral_indicator_const _ h.measurableSet,smul_eq_mul,mul_one]
  rfl

theorem Body.area_eq (h : Body K) :
    (∫ x in left K..right K, height K x) = area K := by
  obtain ⟨p,hp⟩ := h.nonempty
  have he := h.fst_mem hp
  rw [intervalIntegral.integral_of_le (he.1.trans he.2), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero, (height_integral h.compact).2]
  intro x hx
  have hf : fiber K x = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨y,hy⟩ =>
    hx (h.fst_mem (show (x,y) ∈ K from hy))
  simp [height,hf]

theorem Body.width_pos (h : Body K) : 0 < width K := by
  obtain ⟨p,hp⟩ := h.nonempty
  have he := h.fst_mem hp
  refine sub_pos.mpr (lt_of_le_of_ne (he.1.trans he.2) ?_)
  intro heq
  have hpos := h.pos
  rw [← h.area_eq,heq,intervalIntegral.integral_same] at hpos
  exact lt_irrefl _ hpos

private theorem Body.ends (h : Body K) (hx : x ∈ Icc (left K) (right K)) :
    ∃ u v : ℝ, (x,u) ∈ K ∧ (x,v) ∈ K ∧ height K x = v-u := by
  rw [← h.projection] at hx
  obtain ⟨⟨t,u⟩,hp,he⟩ := hx
  change t = x at he
  subst t
  have hn : (fiber K x).Nonempty := ⟨u,hp⟩
  have hc := fiber_compact h.compact x
  have hl := hc.sInf_mem hn
  have hr := hc.sSup_mem hn
  refine ⟨_,_,hl,hr,?_⟩
  have eq : fiber K x = Icc (sInf (fiber K x)) (sSup (fiber K x)) :=
    Subset.antisymm (fun _ h' => ⟨csInf_le hc.bddBelow h',le_csSup hc.bddAbove h'⟩)
      ((fiber_convex h.convex x).ordConnected.out hl hr)
  rw [height,congrArg volume.real eq,Real.volume_real_Icc_of_le (csInf_le hc.bddBelow hr)]

theorem height_mix (hk : Body K) (hl : Body L) (hc : IsCompact S) (hv : Convex ℝ S)
    (hm : Mix a b K L S) (hx : x ∈ Icc (left K) (right K))
    (hy : y ∈ Icc (left L) (right L)) :
    a * height K x + b * height L y ≤ height S (a*x+b*y) := by
  obtain ⟨u,v,hu,hv',he⟩ := hk.ends hx
  obtain ⟨w,z,hw,hz,hf⟩ := hl.ends hy
  have m : Icc (a*u+b*w) (a*v+b*z) ⊆ fiber S (a*x+b*y) :=
    (fiber_convex hv _).ordConnected.out (hm _ hu _ hw) (hm _ hv' _ hz)
  rw [he,hf,height]
  have h := measureReal_mono (μ:=volume) m (fiber_compact hc _).measure_lt_top.ne
  rw [Real.volume_real_Icc] at h
  linarith only [(le_max_left _ _).trans h]

private theorem rescale_int (hc : IsCompact S) (x : ℝ) (ha : 0 < a) :
    IntervalIntegrable (fun t => height S (a*t+x)) volume 0 1 := by
  have h := (height_integral hc).1
  have h' : IntervalIntegrable (height S) volume x (a+x) := h.intervalIntegrable
  simpa only [sub_self,add_sub_cancel_right,zero_div,div_self ha.ne'] using
    (h'.comp_add_right x).comp_mul_left a

private theorem Body.rescale (h : Body K) :
    (∫ t in (0:ℝ)..1, height K (width K*t + left K)) = area K / width K := by
  rw [intervalIntegral.integral_comp_mul_add _ h.width_pos.ne',smul_eq_mul,mul_zero,
    zero_add,mul_one,show width K + left K = right K by simp [width],h.area_eq,div_eq_inv_mul]

private theorem Body.x_mem (h : Body K) (hx : x ∈ Icc (0:ℝ) 1) :
    width K*x + left K ∈ Icc (left K) (right K) := by
  constructor
  · exact le_add_of_nonneg_left (mul_nonneg h.width_pos.le hx.1)
  · have he := mul_le_of_le_one_right h.width_pos.le hx.2
    unfold width at *
    linarith

/-- The width-dependent area bound obtained by integrating combinations
of sections at the same relative horizontal position. -/
theorem area_width (hk : Body K) (hl : Body L) (hc : IsCompact S) (hv : Convex ℝ S)
    (ha : 0 < a) (hb : 0 < b) (hm : Mix a b K L S) :
    (a*width K+b*width L) * (a*(area K/width K)+b*(area L/width L)) ≤ area S := by
  let w := a*width K+b*width L
  let d := a*left K+b*left L
  have hw : 0 < w := add_pos (mul_pos ha hk.width_pos) (mul_pos hb hl.width_pos)
  have h : (∫ t in (0:ℝ)..1, a * height K (width K*t + left K) +
        b * height L (width L*t + left L)) ≤ ∫ t in (0:ℝ)..1, height S (w*t+d) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (((rescale_int hk.compact _ hk.width_pos).const_mul a).add
        ((rescale_int hl.compact _ hl.width_pos).const_mul b)) (rescale_int hc d hw) ?_
    intro t ht
    rw [show w*t+d = a*(width K*t+left K)+b*(width L*t+left L) by unfold w d; ring]
    exact height_mix hk hl hc hv hm (hk.x_mem ht) (hl.x_mem ht)
  rw [intervalIntegral.integral_add ((rescale_int hk.compact _ hk.width_pos).const_mul a)
        ((rescale_int hl.compact _ hl.width_pos).const_mul b),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      hk.rescale,hl.rescale,intervalIntegral.integral_comp_mul_add _ hw.ne',
      smul_eq_mul,mul_zero,zero_add,mul_one,intervalIntegral.integral_of_le
      (le_add_of_nonneg_left hw.le),← div_eq_inv_mul] at h
  rw [mul_comm]
  refine ((le_div_iff₀ hw).mp h).trans ?_
  rw [← (height_integral hc).2]
  exact setIntegral_le_integral (height_integral hc).1
    (Eventually.of_forall fun _ => measureReal_nonneg)

/-- Simultaneous normalized area inequality and the width rigidity statement. -/
theorem equal_area_bound (hk : Body K) (hl : Body L) (hc : IsCompact S) (hv : Convex ℝ S)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hm : Mix a b K L S)
    (he : area K = area L) :
    area K ≤ area S ∧ (area S ≤ area K → width K = width L) := by
  have hw := hk.width_pos
  have hw' := hl.width_pos
  have h := area_width hk hl hc hv ha hb hm
  rw [← he] at h
  have hcoef : 0 < a*b*area K/(width K*width L) :=
    div_pos (mul_pos (mul_pos ha hb) hk.pos) (mul_pos hw hw')
  have e : (a*width K+b*width L) * (a*(area K/width K)+b*(area K/width L)) =
      area K + a*b*area K/(width K*width L) * (width K - width L)^2 := by
    have e' : b = 1-a := by linarith
    rw [e']
    field_simp
    ring
  rw [e] at h
  refine ⟨(le_add_of_nonneg_right (mul_nonneg hcoef.le (sq_nonneg _))).trans h,?_⟩
  intro hle
  by_contra hn
  exact (not_lt_of_ge (h.trans hle)) (lt_add_of_pos_right _
    (mul_pos hcoef (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))))

end Planar.Geometry
