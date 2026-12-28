import OKStripV
import OKClip


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

theorem differencesV (hg : γ∈Icc (0:ℝ) 1) (ht : 0<t) (hu : 0<u)
    (hb : 0≤b) (hd : 0≤d) (he : 0≤e) (h : γ*e*(1+u)≤1) (hs : γ*small u b d e ≤ 1) (hr : ρ∈Icc (0:ℝ) 1) :
    let A := LB.slice u γ t
    let B := folded u γ b e d ρ t
    let R := γ^2*rem₂ u b d e*(t+1)^2
    volume.real (A \ B) ≤ γ*t*(max (1-side u γ b d t) 0 + oneSide b e t) + R ∧
    volume.real (B \ A) ≤ γ*t*(max (side u γ b d t-1) 0 + oneSide (-b) (-e) t) + R := by
  intro A V R
  let B := tilted u γ b e d t
  have hp := hg.1
  have hγ : 0<t+γ*b := by positivity
  have h₁ : 0≤γ*side u γ b d t := by unfold side;positivity
  let D := LB.slice u (γ*side u γ b d t) t
  have hk := span_nn hu hb hd he
  have hA : IsCompact A := LB.compact ..
  have hB : IsCompact B := shell_compact (blade_solid hu hp he hd h).1 _ _
  have hD : IsCompact D := LB.compact ..
  have hm (v : ℝ) : max (γ*v) 0 = γ*max v 0 := by rw [mul_max_of_nonneg _ _ hp,mul_zero]
  have hV : IsCompact V := shell_compact (fold_solid hu hp he hd h hr) _ _
  obtain ⟨hx,hy⟩ := folded_diffs hp hγ hu hd he h hr
  constructor
  · have hsub (x : E) (hx : x∈D \ B) :
        x 1∈Icc 0 (thick t γ (span u b d e)) ∧ x 0 ∈ Icc 0 (γ*(e*x 1-b)) := by
      have hz : x 0≤γ*(e*x 1-b) := le_of_not_gt fun hn =>
        hx.2 ((mem_tilt hp he hγ).mpr ⟨⟨hn.le,hx.1.1.2⟩,hx.1.2⟩)
      exact ⟨⟨hx.1.2.1,strip_mid hg ht hu hb hd he hs hx.1 hz⟩,hx.1.1.1,hz⟩
    have hw := wedge_bound (f:=fun _ => 0) (g:=fun p => γ*(e*p-b)) (b:=b) (e:=e) (hD.measurableSet.diff hB.measurableSet)
      (measure_ne_top_of_subset diff_subset hD.measure_lt_top.ne)
      continuous_const (by fun_prop) hsub (fun p => by ring) hg ht.le hk
    refine (diff_tri (B:=V) hA hD).trans ((add_le_add le_rfl (hx.le.trans hw)).trans_eq ?_)
    unfold D A R rem₂
    rw [slice_diff hu ht hp h₁,show γ-γ*side u γ b d t=γ*(1-side u γ b d t) by ring,
      hm]
    ring


  have hsub (x : E) (hx : x∈B \ D) :
      x 1∈Icc 0 (thick t γ (span u b d e)) ∧ x 0 ∈ Icc (γ*(e*x 1-b)) 0 := by
    have hx' := (mem_tilt hp he hγ).mp hx.1
    have hz : x 0 ≤ 0 := le_of_not_gt fun hn => hx.2 ⟨⟨hn.le,hx'.1.2⟩,hx'.2⟩
    exact ⟨⟨hx'.2.1,strip_low hg ht hu hb hd he hx.1 hz⟩,hx'.1.1,hz⟩
  have hw := wedge_bound (f:=fun p => γ*(e*p-b)) (g:=fun _ => 0) (b:=-b) (e:=-e)
    (hB.measurableSet.diff hD.measurableSet)
    (measure_ne_top_of_subset diff_subset hB.measure_lt_top.ne)
    (by fun_prop) continuous_const hsub (fun p => by ring) hg ht.le hk
  refine (diff_tri (B:=A) hV hD).trans ((add_le_add (hy.le.trans hw) le_rfl).trans_eq ?_)
  unfold D A R
  rw [slice_diff hu ht h₁ hp,show γ*side u γ b d t-γ=γ*(side u γ b d t-1) by ring,
    hm,abs_neg,abs_neg]
  unfold rem₂;ring

theorem fold_bound (hg : γ∈Icc (0:ℝ) 1) (ht : 0<t) (hu : 0<u)
    (hb : 0≤b) (hd : 0≤d) (he : 0≤e) (h : γ*e*(1+u)≤1) (hs : γ*small u b d e ≤ 1) (hρ : ρ∈Icc (0:ℝ) 1) :
    bal (q₂ u γ b d e t) (LB.slice u γ t) (folded u γ b e d ρ t) ≤
      γ*t/2*cost₂ u b d e t + γ^2*C₂ u b d e*(t+1)^2 := by
  have hp := hg.1
  obtain ⟨h₁,h₂⟩ := differencesV hg ht hu hb hd he h hs hρ
  rw [bal_diff _ _ (folded u γ b e d ρ t) (LB.compact ..)
    (shell_compact (fold_solid hu hp he hd h hρ) _ _),max_le_iff]
  have h₃ : max (1-side u γ b d t) 0 ≤ (|1-u*b-d*t|+(1-u*b-d*t))/2 + γ*d*b := by
    unfold side
    rw [max_le_iff]
    constructor <;> linarith only [le_abs_self (1-u*b-d*t),neg_le_abs (1-u*b-d*t),
      mul_nonneg (mul_nonneg hp hd) hb]
  have h₄ : max (side u γ b d t-1) 0 ≤ (|1-u*b-d*t|-(1-u*b-d*t))/2 + γ*d*b := by
    unfold side
    rw [max_le_iff]
    constructor <;> linarith only [le_abs_self (1-u*b-d*t),neg_le_abs (1-u*b-d*t),
      mul_nonneg (mul_nonneg hp hd) hb]
  have hv := mul_le_mul_of_nonneg_left (show t≤(t+1)^2 by nlinarith only [ht,sq_nonneg t])
    (show 0≤γ^2*d*b by positivity)
  obtain ⟨hq,hr⟩ := identities b e t
  rw [hq] at h₁
  rw [hr] at h₂
  unfold cost₂ q₂ C₂
  constructor
  · linarith only [h₁,mul_le_mul_of_nonneg_left h₃ (mul_nonneg hp ht.le),hv]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₄ (mul_nonneg hp ht.le),hv]

end Planar.OK
