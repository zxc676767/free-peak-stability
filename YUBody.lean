import YKTrial
import YBIntegral
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YU
open Ref YR
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {W : ℕ → Set (Space (m+2))} {β y t s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


open YH YJ OP

private theorem choose_side {a b q u : ℝ} (R : ℝ) :
    (u-b)*R - (if b≤a then max ((a-b)*R) 0 else min ((a-b)*R) 0) =
      (u-q)*R - (max R 0*(a-q) - max (-R) 0*(b-q)) := by
  rcases le_total 0 R with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    split
    · rename_i ht
      rw [max_eq_left (mul_nonneg (sub_nonneg.mpr ht) h)]
      ring
    · rename_i ht
      rw [min_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge ht)) h)]
      ring
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    split
    · rename_i ht
      rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) h)]
      ring
    · rename_i ht
      rw [min_eq_right (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_ge ht)) h)]
      ring

theorem body (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (β : ℝ) (x : Space (m+2))
    {c : ℝ} (hs : 0<1+((m+2:ℕ):ℝ)*s) (hc : c ∈ Ioo (-1:ℝ) 1) :
    let U := YJ.residual Y F β x
    let V := fun ω => YJ.profile (m+2) s c (U ω)
    ∃ W : ℕ → Set (Space (m+2)),
      (∀ᶠ j in atTop, PR.Solid (W j) ∧ 0∈interior (W j)) ∧
      ∀ y>0, Strong (fun j ω => (power (trial s (l j) (d j) (G j) β x y) ω -
        power (W j) ω)/(((m+2:ℕ):ℝ)*(l j*d j))) (YB.traceFn (m+2) s U V y) := by
  intro U V
  let r := b (m+2) s c
  let t := b (m+2) s (-c)
  have hr' : 0<r := b_pos hs hc
  have ht : 0<t := b_pos hs (flip hc)
  let A := fun j => trial s (l j) (d j) (G j) β x r
  let B := fun j => trial s (l j) (d j) (G j) β x t
  have hw := (YK.trials hk hz hf hr hd hd' hl hl' hG β x hr' ht).1
  have hv := YK.all_heights hk hz hf hr hd hd' hl hl' hG β x hr' ht
  have hh (z : ℝ) (ω : Dir (m+2)) := choose_side (a:=(T s r)⁻¹) (b:=(T s t)⁻¹)
    (q:=q (m+2) s) (u:=(T s z)⁻¹) (U ω)
  by_cases he : (T s t)⁻¹≤(T s r)⁻¹
  · refine ⟨fun j => YK.upper (A j) (B j),hw.mono fun _ hj => hj.1,fun z hzz =>
      (hv z hzz).1.congr (Eventually.of_forall fun _ _ => rfl) ?_⟩
    intro ω
    have hg := hh z ω
    rw [if_pos he] at hg
    simpa only [mul_assoc] using hg
  · refine ⟨fun j => A j ∩ B j,hw.mono fun _ hj => hj.2,fun z hzz =>
      (hv z hzz).2.congr (Eventually.of_forall fun _ _ => rfl) ?_⟩
    intro ω
    have hg := hh z ω
    rw [if_neg he] at hg
    simpa only [mul_assoc] using hg
end Planar.YU
