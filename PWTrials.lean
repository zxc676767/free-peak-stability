import PWEquality
import PZSharp
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PW
open Dimension ND JS
variable {s c C u v b : ℝ} {B L : ℝ → ℝ}
  {F : ℕ → Space 2 → ℝ} {ε : ℕ → ℝ}

open NP NJ LD LY LU OD
variable {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x : Space 2} {hk : PR.Solid X} {hz : z∈interior X}

/-- Realize the infimum by a diagonal sequence of actual gauges. No
attainment of the geometric infimum is needed. The selected trials
retain their geometric score and exact peak at every large index. -/
theorem diagonal_trials (hl : OC.Limit s u v F m o w X U)
    (ht : PE.Trials hk hz s u v F U x) :
    let a := sInf (PE.scores hk hz s u v U x)
    ∃ (G : ℕ → Space 2 → ℝ) (r V : ℕ → ℝ),
      (∀ᶠ j in atTop, Law s (G j) ∧ BL.mean (G j)=Center.mu 2 s ∧
        M (G j)=M (F j)*Real.exp (clockShift s u v F (r j) j) ∧
        V j∈PE.scores hk hz s u v U x) ∧
      Tendsto V atTop (𝓝 a) ∧
      Tendsto (fun j => BL.tv (F j) (G j)/rate s F j) atTop (𝓝 a) := by
  intro a
  let D := PE.scores hk hz s u v U x
  have hd : BddBelow D := by
    refine ⟨0,?_⟩
    rintro _ ⟨P,r,ξ,ha,rfl⟩
    exact (ht _ ha r ξ).nonneg
  let Q := fun j (e : ℝ) (t : (Space 2 → ℝ) × ℝ × ℝ) =>
    Law s t.1 ∧ BL.mean t.1=Center.mu 2 s ∧
    M t.1=M (F j)*Real.exp (clockShift s u v F t.2.1 j) ∧
    t.2.2∈D ∧ |t.2.2-a|<e ∧ |BL.tv (F j) t.1/rate s F j-a|<e
  have he (e : ℝ) (he : 0<e) : ∀ᶠ j in atTop, ∃ t, Q j e t := by
    obtain ⟨b,hb,hb'⟩ := exists_lt_of_csInf_lt (ht.best hl).1
      (lt_add_of_pos_right a (half_pos he))
    have h₀ : a≤b := csInf_le hd hb
    obtain ⟨P,r,ξ,ha,rfl⟩ := hb
    obtain ⟨_,G,hG,hg⟩ := ht _ ha r ξ
    filter_upwards [hG,Metric.tendsto_nhds.mp hg (e/2) (half_pos he)] with j hj hj'
    rw [Real.dist_eq] at hj'
    refine ⟨⟨G j,r,PD.objective s (PE.profile hk hz s u v U x P r ξ)⟩,
      hj.1,hj.2.1,hj.2.2,⟨P,r,ξ,ha,rfl⟩,?_,?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
      linarith only [he,hb']
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hj'
    exact abs_lt.mpr ⟨by linarith only [he,h₁,h₀],by linarith only [h₂,hb']⟩
  obtain ⟨e,he',hh⟩ := OR.diagonal (fun j e => ∃ t, Q j e t) he
  obtain ⟨g,hg⟩ := OR.choose_eventual (fun j => Q j (e j)) hh
  refine ⟨fun j => (g j).1,fun j => (g j).2.1,fun j => (g j).2.2,
    hg.mono fun j h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,?_,?_⟩
  · refine Metric.tendsto_nhds.mpr fun b hb => ?_
    filter_upwards [hg,he'.eventually_lt_const hb] with j hj h
    rw [Real.dist_eq]
    exact hj.2.2.2.2.1.trans h
  refine Metric.tendsto_nhds.mpr fun b hb => ?_
  filter_upwards [hg,he'.eventually_lt_const hb] with j hj h
  rw [Real.dist_eq]
  exact hj.2.2.2.2.2.trans h

end Planar.PW