import BAPRay
import BAPOrder
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension ND NP NJ OQ OP LU JGTV LK LT JS Ref
open OW YR
variable {n : ℕ} {K : Set (Space n)} {S H J Y : ℕ → Set (Space n)}
  {d a : ℕ → ℝ} {α : ℝ} {F G : Dir n → ℝ} {U V : ℕ → Dir n → ℝ}

theorem midpoint [Nontrivial (Space n)] (hn : 1<n) (h : Aligned K S H J d F) :
    Strong (fun j ω => (power (J j) ω-power (S j) ω)/d j)
      (fun ω => (n:ℝ)*power K ω*F ω) := by
  have ht : (1/2:ℝ)∈Icc 0 1 := by constructor <;> norm_num
  have hm : ∃ D>0, ∀ᶠ j in atTop, |volume.real (J j)-1| ≤ D*(d j)^2 := by
    obtain ⟨D,hD,h₁⟩ := h.deficit
    refine ⟨D,hD,Eventually.of_forall fun j => ?_⟩
    have h₂ : 1≤volume.real (J j) := by
      rw [h.midpoint,OP.mid]
      exact mix_lb (by omega) (h.left j) (h.right j) (h.unitA j) (h.unitB j) ht
    rw [abs_of_nonneg (sub_nonneg.mpr h₂)]
    exact h₁ j
  have h₀ := read hn h (tendsto_const_nhds (x:=(1/2:ℝ)))
    (Y:=J) (h.pair.mono fun _ hj => ⟨hj.c,hj.c0⟩) hm
  refine (h₀ ?_).congr (Eventually.of_forall fun _ _ => rfl) (fun ω => by ring)
  filter_upwards [h.pair] with j hj
  have he : ON.segment (S j) (H j) (1/2) ⊆ J j := by
    rw [h.midpoint,OP.mid,OR.mid_segment]
  exact Or.inl (inner_rays hj.a hj.b hj.c hj.a0 hj.b0 ht he).2

theorem between [Nontrivial (Space n)] (hn : 1<n) (h : Aligned K S H J d F)
    (ha : Tendsto a atTop (𝓝 α))
    (hy : ∀ᶠ j in atTop, PR.Solid (Y j))
    (hm : ∃ D>0, ∀ᶠ j in atTop, |volume.real (Y j)-1| ≤ D*(d j)^2)
    (hgeo : (∀ᶠ j in atTop, a j∈Icc (0:ℝ) 1 ∧ ON.segment (S j) (H j) (a j) ⊆ Y j) ∨
        (∀ᶠ j in atTop, Beyond (S j) (H j) (Y j) (a j)) ∨
        (∀ᶠ j in atTop, Beyond (H j) (S j) (Y j) (1-a j))) :
    (∀ᶠ j in atTop, PR.Solid (Y j) ∧ 0∈interior (Y j)) ∧
    Strong (fun j ω => (power (Y j) ω-power (S j) ω)/d j)
      (fun ω => (n:ℝ)*power K ω*(2*α*F ω)) := by
  have hv : Tendsto (fun j => volume.real (Y j)) atTop (𝓝 1) := by
    obtain ⟨D,_,hD⟩ := hm
    have ht := (h.scale.pow 2).const_mul D
    simp only [zero_pow (by decide : 2≠0),mul_zero] at ht
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (hD.mono fun _ hj => by rw [Real.dist_eq];exact hj) ht
  rcases hgeo with hi|hb|hb
  · have hh := ((h.pair.and hy).and hi).mono fun j hj =>
      inner_rays hj.1.1.a hj.1.1.b hj.1.2 hj.1.1.a0 hj.1.1.b0 hj.2.1 hj.2.2
    refine ⟨hy.and (hh.mono fun _ hj => hj.1),?_⟩
    exact read hn h ha (hy.and (hh.mono fun _ hj => hj.1)) hm
      (hh.mono fun _ hj => .inl hj.2)
  · have hh := beyond_center h ha hy hv hb
    refine ⟨hy.and hh,read hn h ha (hy.and hh) hm ?_⟩
    filter_upwards [h.pair,hy,hh,hb] with j hj hj' h₀ h₁
    exact Or.inr (h₁.rays hj.a hj.b hj' hj.a0 hj.b0 h₀)
  have hh := beyond_center (OT.swap h) (ha.const_sub 1) hy hv hb
  refine ⟨hy.and hh,read hn h ha (hy.and hh) hm ?_⟩
  filter_upwards [h.pair,hy,hh,hb] with j hj hj' h₀ h₁
  refine Or.inr fun ω => (h₁.rays hj.b hj.a hj' hj.b0 hj.a0 h₀ ω).trans_eq ?_
  unfold rayLine
  rw [sub_sub_cancel,add_comm]

end Planar.BAP
