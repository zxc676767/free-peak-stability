import OKCum

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {e : ℝ}
theorem slice_diff (hu : 0<u) (ht : 0<t) (ha : 0≤a) (hb : 0≤b) :
    volume.real (LB.slice u a t \ LB.slice u b t) = t*max (a-b) 0 := by
  rcases le_total a b with h|h
  · have hsub : LB.slice u a t ⊆ LB.slice u b t :=
      fun x hx => ⟨hx.1,hx.2.1,by linarith only [hx.2.2,h]⟩
    rw [diff_eq_empty.mpr hsub,measureReal_empty,max_eq_right (sub_nonpos.mpr h),mul_zero]
  have hsub : LB.slice u b t ⊆ LB.slice u a t :=
    fun x hx => ⟨hx.1,hx.2.1,by linarith only [hx.2.2,h]⟩
  rw [measureReal_diff hsub (LB.compact ..).measurableSet (LB.compact ..).measure_lt_top.ne,
    slice_volume hu ha ht.le,slice_volume hu hb ht.le,max_eq_left (sub_nonneg.mpr h)]
  ring

def rem₂ (u b d e : ℝ) := tail (span u b d e) |b| |e|

theorem differences (hg : γ∈Icc (0:ℝ) 1) (ht : 0<t) (hu : 0<u)
    (hb : 0≤b) (hd : 0≤d) (he : 0≤e) (h : γ*e*(1+u)≤1) :
    let A := LB.slice u γ t
    let B := tilted u γ b e d t
    let R := γ^2*rem₂ u b d e*(t+1)^2
    volume.real (A \ B) ≤ γ*t*(max (1-side u γ b d t) 0 + oneSide b e t) + R ∧
    volume.real (B \ A) ≤ γ*t*(max (side u γ b d t-1) 0 + oneSide (-b) (-e) t) + R := by
  intro A B R
  have hp := hg.1
  have hγ : 0<t+γ*b := by positivity
  have h₁ : 0≤γ*side u γ b d t := by unfold side;positivity
  let D := LB.slice u (γ*side u γ b d t) t
  have hk := span_nn hu hb hd he
  have hA : IsCompact A := LB.compact ..
  have hB : IsCompact B := shell_compact (blade_solid hu hp he hd h).1 _ _
  have hD : IsCompact D := LB.compact ..
  have hm (v : ℝ) : max (γ*v) 0 = γ*max v 0 := by rw [mul_max_of_nonneg _ _ hp,mul_zero]
  constructor
  · have hsub (x : E) (hx : x∈(A \ B) ∩ D) :
        x 1∈Icc 0 (thick t γ (span u b d e)) ∧ x 0 ∈ Icc 0 (γ*(e*x 1-b)) := by
      have hz : x 0≤γ*(e*x 1-b) := le_of_not_gt fun hn =>
        hx.1.2 ((mem_tilt hp he hγ).mpr ⟨⟨hn.le,hx.1.1.1.2⟩,hx.2.2⟩)
      exact ⟨⟨hx.1.1.2.1,strip_high hg ht hu hb hd he hx.1.1 hz⟩,hx.1.1.1.1,hz⟩
    have hw := wedge_bound (f:=fun _ => 0) (g:=fun p => γ*(e*p-b)) (b:=b) (e:=e) ((hA.measurableSet.diff hB.measurableSet).inter hD.measurableSet)
      (measure_ne_top_of_subset inter_subset_right hD.measure_lt_top.ne)
      continuous_const (by fun_prop) hsub (fun p => by ring) hg ht.le hk
    refine (diff_cover (D:=D) hA.measure_lt_top.ne).trans ((add_le_add le_rfl hw).trans_eq ?_)
    unfold D A R rem₂
    rw [slice_diff hu ht hp h₁,show γ-γ*side u γ b d t=γ*(1-side u γ b d t) by ring,
      hm]
    ring


  have hc : (B \ A) ⊆ D \ A ∪ ((B \ A) \ D) := by
    intro x hx
    by_cases hx' : x∈D
    · exact Or.inl ⟨hx',hx.2⟩
    exact Or.inr ⟨hx,hx'⟩
  have hsub (x : E) (hx : x∈(B \ A) \ D) :
      x 1∈Icc 0 (thick t γ (span u b d e)) ∧ x 0 ∈ Icc (γ*(e*x 1-b)) 0 := by
    have hx' := (mem_tilt hp he hγ).mp hx.1.1
    have hz : x 0 ≤ 0 := le_of_not_gt fun hn => hx.2 ⟨⟨hn.le,hx'.1.2⟩,hx'.2⟩
    exact ⟨⟨hx'.2.1,strip_low hg ht hu hb hd he hx.1.1 hz⟩,hx'.1.1,hz⟩
  have hw := wedge_bound (f:=fun p => γ*(e*p-b)) (g:=fun _ => 0) (b:=-b) (e:=-e)
    ((hB.measurableSet.diff hA.measurableSet).diff hD.measurableSet)
    (measure_ne_top_of_subset (diff_subset.trans diff_subset) hB.measure_lt_top.ne)
    (by fun_prop) continuous_const hsub (fun p => by ring) hg ht.le hk
  have hfin : volume (D \ A ∪ ((B \ A) \ D)) ≠ ∞ := measure_union_ne_top (measure_ne_top_of_subset diff_subset hD.measure_lt_top.ne)
    (measure_ne_top_of_subset (diff_subset.trans diff_subset) hB.measure_lt_top.ne)
  refine (measureReal_mono hc hfin).trans ((measureReal_union_le _ _).trans
    ((add_le_add le_rfl hw).trans_eq ?_))
  unfold D A R
  rw [slice_diff hu ht h₁ hp,show γ*side u γ b d t-γ=γ*(side u γ b d t-1) by ring,
    hm,abs_neg,abs_neg]
  unfold rem₂;ring

end Planar.OK
