import YULimit
import YUBody
import YUEstimate
import ZTMotion
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YU
open Ref YR
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {W : ℕ → Set (Space (m+2))} {β y t s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


open YJ OP

theorem upper (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hlittle : Tendsto (fun j => (l j)^(m+2)/d j) atTop (𝓝 0)) :
    ∀ r : ℝ, joint s Y F / (2*volume.real Y) < r →
      ∀ᶠ j in atTop, FP.dist s (G j)/(l j*d j)<r := by
  have hn : 0<m+2 := by omega
  have hm := ZT.recovery_motion hk hz hf hr hd hd'
  obtain ⟨β,x,he⟩ := attained hm hs
  let U := YJ.residual Y F β x
  have hu : Integrable U (σ (m+2)) := residual_int hm β x
  obtain ⟨c,hc,hb⟩ := balance_exists hn hs (plus_nn (σ (m+2)) U) (minus_nn (σ (m+2)) U)
  let V := fun ω => YJ.profile (m+2) s c (U ω)
  obtain ⟨hi,hv,ho⟩ := realize hn hs hu hc hb
  obtain ⟨W,hw,hw'⟩ := body hk hz hf hr hd hd' hl hl' hG β x hs hc
  have h1 : (0:ℝ)<1 := zero_lt_one
  have ht := (trial_geometry hk hz hr hl hl' hd' hG β x h1).2.2
  have hq := (pair_limit hn (fun j => mul_pos (hl j) (hd j)) ht hw (hw' 1 h1)).1
  obtain ⟨B,hB⟩ : ∃ B, ∀ᶠ j in atTop, delta (W j)
      (trial s (l j) (d j) (G j) β x 1)/(l j*d j) ≤ B := by
    refine ⟨(∫ ω, |YB.traceFn (m+2) s U V 1 ω| ∂σ (m+2))+1,(hq.eventually_lt_const (lt_add_one _)).mono fun j hj => ?_⟩
    rw [delta_symm]
    exact hj.le
  obtain ⟨C,_,hc'⟩ := envelope_of_delta hk hz hf hr hd hd' hl hl' hG β x h1
    (hw.mono fun _ hj => hj.1) hB
  have ht' := body_mass hk hz hr hd hd' hl hl' hG β x h1 (hw.mono fun _ hj => hj.1) hB
  have hg := real_models hs hd' hl hl' (hG.mono fun _ hj => hj.1) β x (W:=W)
    (add_pos hk.pos zero_lt_one) ((hw.and (ht'.eventually_lt_const (lt_add_one _))).mono
      fun _ hh => ⟨hh.1.1,interior_subset hh.1.2,hh.2.le⟩)
  have hlm := fun y hy => limits hk hz hr hd hd' hl hl' hG β x (y:=y) hy hw (hw' y hy)
  have ha := YB.mass_abs hn hs hu hi
  rw [ho,show score (m+2) s (plus (σ (m+2)) U) (minus (σ (m+2)) U)=joint s Y F from he] at ha
  obtain ⟨q,hq₁,hq₂⟩ := estimate (H:=fun j y =>
      shell (W j) ((l j*d j) • x) (T s y+2*l j+l j*d j*β))
    (C:=4*(volume.real Y+1)*2^(m+3)*2^(m+3))
    hk hr hd hl hl' hs hG hlittle (hg.mono fun _ hj => hj.1)
    (hg.mono fun _ hj => ⟨hj.2.1.aestronglyMeasurable,hj.2.2.1.aestronglyMeasurable⟩)
    ha (YB.mass_signed hn hs hu hi hv) (fun y hy => (hlm y hy).1) (fun y hy => (hlm y hy).2)
    hc' (hg.mono fun _ hj => hj.2.2.2)
  rw [←mul_assoc 2,mul_div_mul_right _ _ (FG.J_pos hs).ne'] at hq₂
  intro r hr'
  filter_upwards [hq₁,hq₂.eventually_lt_const hr'] with j hj hj'
  exact (div_le_div_of_nonneg_right hj (mul_pos (hl j) (hd j)).le).trans_lt hj'
end Planar.YU
