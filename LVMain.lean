import LVScale
import LVRadius

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}

open LJ
variable {S : Base n} {K : ℝ≥0} {F : Space n → Space n}
  {u w : Space n} {R D P : ℝ}

variable {φ : Space n → ℝ} {G : Space n → Space n →L[ℝ] ℝ}
    {L : ℝ≥0} {M : ℝ}


/-- A single sequence of transport displacements works simultaneously
for every smooth test with Lipschitz differential. -/
theorem first_variation (hn : 0<n) (hR : 0<R)
    {A B C : ℕ → Set (Space n)} {δ : ℕ → ℝ}
    (ha : ∀ j, PR.Solid (A j)) (hb : ∀ j, PR.Solid (B j))
    (hA : ∀ j, volume.real (A j)=1) (hB : ∀ j, volume.real (B j)=1)
    (hm : ∀ j, C j = JS.mix (A j) (B j) (1/2))
    (hc : ∀ j, C j ⊆ closedBall 0 R) (hv' : ∀ j, volume.real (C j) ≤ 2)
    (hδ : ∀ j, 0 < δ j) (ht : Tendsto δ atTop (𝓝 0))
    (he : ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2) :
    ∃ (X Y : ℕ → Space n → Space n) (w : ℕ → Space n),
      let F := fun j => scaled (X j) (w j) (δ j)
      (∀ j, Transport (A j) (C j) (X j) (Y j)) ∧
      (∀ j, Continuous (F j) ∧
        IntegrableOn (fun x => ‖F j x‖^2) (C j) ∧
        (∫ x in C j, ‖F j x‖^2) ≤ 24*(2*R*2^n)^2*D ∧
        IntegrableOn (fun x => ‖fderiv ℝ (F j) x‖^2) (C j) ∧
        (∫ x in C j, ‖fderiv ℝ (F j) x‖^2) ≤ 2*D) ∧
      (∀ (φ : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ) (L : ℝ≥0),
        (∀ x, HasFDerivAt φ (G x) x) → LipschitzWith L G →
        Tendsto (fun j => ((∫ x in A j, φ (x-w j)) - (∫ x in C j, φ x))/δ j -
          ∫ x in C j, G x (F j x)) atTop (𝓝 0)) := by
  have hv (j) : 1 ≤ volume.real (C j) := by
    rw [hm]
    exact JS.mix_lb hn (ha j) (hb j) (hA j) (hB j) (by norm_num)
  have hex (j) : ∃ X Y, Transport (A j) (C j) X Y := by
    rw [hm]
    exact exists_transport hn (ha j) (hb j) (hA j) (hB j)
  choose X Y h using hex
  choose w hw hs using fun j => (h j).movement hn (hv j) (hv' j) hR (hc j)
  refine ⟨X,Y,w,h,fun j => (h j).scaled_bound (hδ j) (he j) (by positivity) (hs j),?_⟩
  intro φ G L hd hl
  have hf : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Space n) (5*R+2*(2*R*2^n))).exists_bound_of_continuousOn
    hf.continuousOn
  have hp (j) (x : Space n) (hx : x∈A j) : |φ (x-w j)| ≤ |M| := by
    rw [← Real.norm_eq_abs]
    exact (hM _ ((h j).translated (hb j) (hm j) (hv j) (hv' j) hR (hc j)
      (hw j) x hx)).trans (le_abs_self _)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ => abs_nonneg _)
    (fun j => (h j).scaled_test (hδ j) (he j) (by positivity) (hs j) hd hl
      (abs_nonneg M) (hp j)) ?_
  simpa only [mul_zero] using ht.const_mul ((|M|+L*(24*(2*R*2^n)^2))*D)

end Planar.LV

