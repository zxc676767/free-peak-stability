import PRCuts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Coordinates and cumulative volumes of cuts of a body in split space. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.PR
open ND Dimension
variable {n : ℕ} {K L S : Set (Split n)} {x y t a b c : ℝ}

structure Body (K : Set (Split n)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  pos : 0 < volume.real K

theorem Body.nonempty (h : Body K) : K.Nonempty := by
  by_contra hn
  have hp := h.pos
  simp [not_nonempty_iff_eq_empty.mp hn] at hp

theorem Body.left_mem (h : Body K) : left K ∈ Prod.fst '' K :=
  (h.compact.image continuous_fst).sInf_mem (h.nonempty.image _)

theorem Body.right_mem (h : Body K) : right K ∈ Prod.fst '' K :=
  (h.compact.image continuous_fst).sSup_mem (h.nonempty.image _)

theorem Body.projection (h : Body K) : Prod.fst '' K = Icc (left K) (right K) := by
  apply Subset.antisymm
  · intro x hx
    have hc := h.compact.image continuous_fst
    exact ⟨csInf_le hc.bddBelow hx, le_csSup hc.bddAbove hx⟩
  · have hv : Convex ℝ (Prod.fst '' K) := h.convex.linear_image (LinearMap.fst ℝ ℝ (Space n))
    exact hv.ordConnected.out h.left_mem h.right_mem

theorem Body.fst_mem (h : Body K) {p : Split n} (hp : p ∈ K) :
    p.1 ∈ Icc (left K) (right K) := h.projection ▸ (mem_image_of_mem Prod.fst hp)

theorem Body.area_eq (h : Body K) :
    (∫ x in left K..right K, height K x) = volume.real K := by
  obtain ⟨p,hp⟩ := h.nonempty
  have he := h.fst_mem hp
  rw [intervalIntegral.integral_of_le (he.1.trans he.2), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero, (height_integral h.compact).2.2]
  intro x hx
  have hf : slice K x = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨y,hy⟩ =>
    hx (h.fst_mem (show (x,y) ∈ K from hy))
  simp [height,hf]

theorem Body.width_pos (h : Body K) : 0 < (right K - left K) := by
  obtain ⟨p,hp⟩ := h.nonempty
  have he := h.fst_mem hp
  refine sub_pos.mpr (lt_of_le_of_ne (he.1.trans he.2) ?_)
  intro heq
  have hpos := h.pos
  rw [← h.area_eq,heq,intervalIntegral.integral_same] at hpos
  exact lt_irrefl _ hpos

theorem below_compact (h : IsCompact K) (x : ℝ) : IsCompact (below K x) :=
  h.inter_right (isClosed_le continuous_fst continuous_const)

theorem above_compact (h : IsCompact K) (x : ℝ) : IsCompact (above K x) :=
  h.inter_right (isClosed_le continuous_const continuous_fst)

theorem below_convex (h : Convex ℝ K) (x : ℝ) : Convex ℝ (below K x) :=
  h.inter (convex_halfSpace_le (LinearMap.fst ℝ ℝ (Space n)).isLinear x)

theorem above_convex (h : Convex ℝ K) (x : ℝ) : Convex ℝ (above K x) :=
  h.inter (convex_halfSpace_ge (LinearMap.fst ℝ ℝ (Space n)).isLinear x)

theorem area_below (h : IsCompact K) (x : ℝ) :
    volume.real (below K x) = ∫ t in Iic x, height K t := by
  have e : height (below K x) = (Iic x).indicator (height K) := by
    ext t
    by_cases ht : t ≤ x
    · have he : slice (below K x) t = slice K t := by
        ext u
        simp [slice,below,ht]
      simp [indicator,height,ht,he]
    · have he : slice (below K x) t = ∅ := by
        ext u
        simp [slice,below,ht]
      simp [indicator,height,ht,he]
  rw [← (height_integral (below_compact h x)).2.2,e,integral_indicator measurableSet_Iic]

theorem area_cut (h : IsCompact K) (x : ℝ) :
    volume.real (below K x) + volume.real (above K x) = volume.real K := by
  have e : height (above K x) = (Ici x).indicator (height K) := by
    ext t
    by_cases ht : x ≤ t
    · have he : slice (above K x) t = slice K t := by
        ext u
        simp [slice,above,ht]
      simp [indicator,height,ht,he]
    · have he : slice (above K x) t = ∅ := by
        ext u
        simp [slice,above,ht]
      simp [indicator,height,ht,he]
  have hi := (height_integral h).2.1
  rw [area_below h,← (height_integral (above_compact h x)).2.2,e,
    integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
    intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn,(height_integral h).2.2]

end Planar.PR