import LogConcavity
import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.Semicontinuous
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Interval superlevels and the one-dimensional radius, including
the zero slice obtained by closing the positive set. -/

noncomputable section
open MeasureTheory Set Filter
namespace Planar.RealLine

def length (K : Set ℝ) : ℝ := volume.real K
def Mix (a b : ℝ) (K L S : Set ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ L, a • x + b • y ∈ S

private theorem width_eq {K : Set ℝ} (hc : IsCompact K) (hv : Convex ℝ K)
    (hn : K.Nonempty) : length K = sSup K - sInf K := by
  have hl := hc.sInf_mem hn
  have hr := hc.sSup_mem hn
  have e : K = Icc (sInf K) (sSup K) :=
    Subset.antisymm (fun _ h => ⟨csInf_le hc.bddBelow h,le_csSup hc.bddAbove h⟩)
      (hv.ordConnected.out hl hr)
  rw [length,congrArg volume.real e,Real.volume_real_Icc_of_le (csInf_le hc.bddBelow hr)]

theorem length_mix {K L S : Set ℝ} {a b : ℝ} (hk : IsCompact K) (hl : IsCompact L)
    (hvk : Convex ℝ K) (hvl : Convex ℝ L) (hkn : K.Nonempty) (hln : L.Nonempty)
    (hc : IsCompact S) (hv : Convex ℝ S) (h : Mix a b K L S) :
    a * length K + b * length L ≤ length S := by
  have sub : Icc (a*sInf K+b*sInf L) (a*sSup K+b*sSup L) ⊆ S :=
    hv.ordConnected.out (h _ (hk.sInf_mem hkn) _ (hl.sInf_mem hln))
      (h _ (hk.sSup_mem hkn) _ (hl.sSup_mem hln))
  have hm := measureReal_mono (μ:=volume) sub hc.measure_lt_top.ne
  rw [Real.volume_real_Icc] at hm
  rw [width_eq hk hvk hkn,width_eq hl hvl hln,length]
  linarith only [(le_max_left _ _).trans hm]

def hom (z : ℝ) (r : ℝ) (x : ℝ) := r • x + (1-r) • z
def dilate (K : Set ℝ) (z : ℝ) (r : ℝ) := hom z r '' K
def positive (g : ℝ → ℝ) := {x | 0 < g x}
def level (g : ℝ → ℝ) (t : ℝ) := {x | t ≤ g x}
def radius (g : ℝ → ℝ) (t : ℝ) :=
  if t = 0 then 1 else length (level g t) / length (closure (positive g))

structure Shape (g : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ g x
  upper : ∀ x, g x ≤ 1
  peak : ∃ x, g x = 1
  usc : UpperSemicontinuous g
  concave : ConcaveOn ℝ (positive g) g
  compact : IsCompact (closure (positive g))
  pos : 0 < length (closure (positive g))

variable {K : Set ℝ} {g : ℝ → ℝ} {z : ℝ} {r t : ℝ}

theorem hom_eq (z : ℝ) (r : ℝ) : hom z r = AffineMap.homothety z r := by
  ext x
  simp [hom,AffineMap.homothety_apply]
  ring

theorem length_closure (h : Convex ℝ K) : length K = length (closure K) := by
  apply measureReal_congr
  apply ae_iff.mpr
  apply measure_mono_null _ (h.addHaar_frontier volume)
  intro x hx
  change ¬ ((x ∈ K) = (x ∈ closure K)) at hx
  refine ⟨?_,?_⟩
  · by_contra hn
    exact hx (propext ⟨fun h => subset_closure h,fun h => (hn h).elim⟩)
  · exact fun hi => hx (propext ⟨fun h => subset_closure h,fun _ => interior_subset hi⟩)

theorem Shape.length_positive (h : Shape g) :
    length (positive g) = length (closure (positive g)) := length_closure h.concave.1

theorem level_sub (g : ℝ → ℝ) (ht : 0 < t) : level g t ⊆ positive g :=
  fun _ hx => ht.trans_le hx

theorem Shape.level_compact (h : Shape g) (ht : 0 < t) : IsCompact (level g t) :=
  h.compact.of_isClosed_subset (h.usc.isClosed_preimage t) ((level_sub g ht).trans subset_closure)

theorem Shape.level_convex (h : Shape g) (ht : 0 < t) : Convex ℝ (level g t) := by
  intro x hx y hy a b ha hb hab
  apply le_trans _ (h.concave.2 (level_sub g ht hx) (level_sub g ht hy) ha hb hab)
  have hu := add_le_add (mul_le_mul_of_nonneg_left (show t ≤ g x from hx) ha)
    (mul_le_mul_of_nonneg_left (show t ≤ g y from hy) hb)
  rwa [← add_mul,hab,one_mul] at hu

def slice (g : ℝ → ℝ) (t : ℝ) :=
  if t = 0 then closure (positive g) else level g t

variable {g : ℝ → ℝ} {x y a b t : ℝ}

@[simp] theorem slice_zero (g : ℝ → ℝ) : slice g 0 = closure (positive g) := by
  simp [slice]

theorem slice_pos (g : ℝ → ℝ) (ht : 0 < t) : slice g t = level g t := if_neg ht.ne'

namespace Shape
variable (h : Shape g)
include h

theorem slice_compact (ht : 0 ≤ t) : IsCompact (slice g t) := by
  rcases ht.eq_or_lt with h0|hp
  · rw [← h0,slice_zero]
    exact h.compact
  · rw [slice_pos _ hp]
    exact h.level_compact hp

theorem slice_convex (ht : 0 ≤ t) : Convex ℝ (slice g t) := by
  rcases ht.eq_or_lt with h0|hp
  · rw [← h0,slice_zero]
    exact h.concave.1.closure
  · rw [slice_pos _ hp]
    exact h.level_convex hp

theorem slice_eq (ht : 0 ≤ t) :
    slice g t = closure (positive g ∩ level g t) := by
  rcases ht.eq_or_lt with h0|hp
  · rw [← h0,slice_zero,inter_eq_self_of_subset_left (show positive g ⊆ level g 0 from
      fun _ _ => h.nonneg _)]
  · rw [slice_pos _ hp,inter_eq_self_of_subset_right (level_sub g hp),
      (h.level_compact hp).isClosed.closure_eq]

theorem slice_ne (ht : t ∈ Icc (0:ℝ) 1) : (slice g t).Nonempty := by
  obtain ⟨z,hz⟩ := h.peak
  rw [h.slice_eq ht.1]
  exact ⟨z,subset_closure ⟨show 0 < g z by rw [hz]; exact zero_lt_one,ht.2.trans_eq hz.symm⟩⟩

theorem slice_mix (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    Mix a b (slice g x) (slice g y) (slice g (a*x+b*y)) := by
  have hc := (h.slice_compact (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))).isClosed
  rw [h.slice_eq hx,h.slice_eq hy]
  intro u hu v hv
  apply closure_minimal (s := positive g ∩ level g y)
    (t := (fun v' => a • u + b • v') ⁻¹' slice g (a*x+b*y)) _ (hc.preimage (by fun_prop)) hv
  intro v' hv'
  apply closure_minimal (s := positive g ∩ level g x)
    (t := (fun u' => a • u' + b • v') ⁻¹' slice g (a*x+b*y)) _ (hc.preimage (by fun_prop)) hu
  intro u' hu'
  rw [h.slice_eq (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))]
  refine subset_closure ⟨h.concave.1 hu'.1 hv'.1 ha hb hab,?_⟩
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hu'.2 ha)
    (mul_le_mul_of_nonneg_left hv'.2 hb)) (h.concave.2 hu'.1 hv'.1 ha hb hab)

theorem slice_length (ht : 0 ≤ t) :
    length (slice g t) = radius g t * length (closure (positive g)) := by
  rcases ht.eq_or_lt with h0|hp
  · simp [← h0,radius]
  · rw [slice_pos _ hp,radius,if_neg hp.ne',div_mul_cancel₀ _ h.pos.ne']

theorem radius_upper (ht : 0 < t) : radius g t ≤ 1 := by
  rw [radius,if_neg ht.ne']
  exact (div_le_one h.pos).mpr
    (measureReal_mono ((level_sub g ht).trans subset_closure) h.compact.measure_lt_top.ne)

theorem radius_spec : Radius (radius g) := by
  refine ⟨⟨convex_Icc _ _,?_⟩,by simp [radius],?_,fun _ ht => h.radius_upper ht.1⟩
  · intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    have ht := add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
    have hl := length_mix (h.slice_compact hx.1) (h.slice_compact hy.1)
      (h.slice_convex hx.1) (h.slice_convex hy.1) (h.slice_ne hx) (h.slice_ne hy)
      (h.slice_compact ht) (h.slice_convex ht) (h.slice_mix hx.1 hy.1 ha hb hab)
    rw [h.slice_length hx.1,h.slice_length hy.1,h.slice_length ht,
      ← mul_assoc,← mul_assoc,← add_mul] at hl
    exact le_of_mul_le_mul_right hl h.pos
  · rw [radius,if_neg one_ne_zero]
    exact div_nonneg measureReal_nonneg h.pos.le

end Shape
end Planar.RealLine
