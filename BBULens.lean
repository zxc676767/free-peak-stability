import BBUTent
import BBGBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBU
open Dimension Ref HG BAV NP
variable {n : ℕ} {s c d y r t a b z u v w ε η ρ δ : ℝ} {K P W A : Set (Space n)}
  {x p : Space n} {f g : Space n → ℝ}

open BBG

theorem top_negative (hx : x∈-(cap n ρ)) : x∈box n ∧ depth x < ρ := by
  change -x∈cap n ρ at hx
  have h : total n (-x) < -width n ρ := hx.2
  rw [map_neg,width] at h
  exact ⟨by simpa using box_neg hx.1,by unfold depth;linarith⟩

theorem high_cap (hn : 1<n) (hv : v∈Ioo (0:ℝ) 1) (hρ : ρ∈Ioo (0:ℝ) 1) :
    tent n ε u v ∩ -(cap n ρ) = -((fun y => corner n (-1)+y) '' capPyrOpen n ε u ρ) := by
  ext x
  change _ ↔ -x∈(fun y => corner n (-1)+y) '' capPyrOpen n ε u ρ
  constructor
  · rintro ⟨hx,hx'⟩
    refine ⟨corner n 1-x,?_,?_⟩
    · have he : total n (corner n 1-x)=depth x := by rw [map_sub,total_corner,depth,mul_one]
      unfold capPyrOpen
      rw [mem_setOf,he]
      exact ⟨fun i => sub_nonneg.mpr (hx.1 i).2,hx.2.1,(top_negative hx').2,hx.2.2.2⟩
    ext i
    change -1+(1-x i) = -x i
    ring
  rintro ⟨y,hy,he⟩
  have hi (i : Fin n) : 1-x i=y i := by
    have h : -1+y i= -x i := congrArg (fun z : Space n => z i) he
    linarith
  have hd : depth x=total n y := by simp [depth_sum,hi,total_apply]
  have hm : total n x>width n ρ := by
    unfold depth at hd
    unfold width
    linarith only [hd,hy.2.2.1]
  have hb : x∈box n := by
    intro i
    change x i ∈ Icc (-1:ℝ) 1
    have h' := coord_lt (show y∈simplex n ρ from ⟨hy.1,hy.2.2.1⟩) i
    constructor <;> linarith only [hi i,h',hρ.2,hy.1 i]
  refine ⟨⟨hb,hd.symm ▸ hy.2.1,?_,?_⟩,box_neg hb,?_⟩
  · linarith only [hm,width_pos hn hv,width_pos hn hρ]
  · intro i
    rw [hi,hd]
    exact hy.2.2.2 i
  change total n (-x) < -width n ρ
  rwa [map_neg,neg_lt_neg_iff]

theorem low_cap (hn : 1<n) (hε : 0<ε) (hu : ε<u) (hu' : u<1) (hρ : ρ∈Ioo (0:ℝ) 1) :
    tent n ε u v ∩ cap n ρ = cap n ρ \ cap n (min v ρ) := by
  ext x
  constructor
  · rintro ⟨hx,hb⟩
    refine ⟨hb,fun h => ?_⟩
    have ht : total n x < -width n (min v ρ) := h.2
    exact not_lt.mpr hx.2.2.1 (ht.trans_le (neg_le_neg (sub_le_sub_left (min_le_left v ρ) _)))
  rintro ⟨hx,hx'⟩
  have hh : -width n v≤total n x := by
    by_contra! h
    refine hx' ⟨hx.1,?_⟩
    change total n x < -width n (min v ρ)
    rcases le_total v ρ with h'|h'
    · rwa [min_eq_left h']
    rw [min_eq_right h']
    exact hx.2
  have hd : u≤depth x := by
    have ht : total n x < -width n ρ := hx.2
    have hh' : (1:ℝ) < n := by exact_mod_cast hn
    unfold depth
    linarith only [ht,hu',hh',width_pos hn hρ]
  exact ⟨⟨hx.1,hu.le.trans hd,hh,sloped hε hu hx.1 hd⟩,hx⟩

theorem solid (hn : 1<n) (hε : 0<ε) (hu : ε<u) (hu' : u<1) (hv : v<1) :
    PR.Solid (tent n ε u v) := by
  have hh := tent_compact n ε u v
  have ht := cut_solid hn (show max u v∈Ioo (0:ℝ) 1 from
    ⟨(hε.trans hu).trans_le (le_max_left _ _),max_lt hu' hv⟩)
  exact ⟨hh,tent_convex n ε u v,ht.pos.trans_le
    (measureReal_mono (inner hε hu (le_max_left _ _) (le_max_right _ _)) hh.measure_lt_top.ne)⟩

end Planar.BBU
