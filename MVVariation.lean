import MVChart
import MVInverse
import MVApprox

/-! Supporting first variation. In the nonsupporting case the entire
neighborhood of the moment vector is realized by strictly concave
profiles arbitrarily close to the initial profile. The proof is uniform
over all positive dimensions and all finite numbers of tests. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.MT
open Var
variable {I : Set ℝ} {R w : ℝ → ℝ} {n k : ℕ} {η : ℕ → ℝ → ℝ}

theorem variation_strong (h : System I n w η k) (hr : Adm I R) :
    (∀ ε > (0:ℝ), J I n w η k R ∈ interior (J I n w η k ''
      {S | Adm I S ∧ StrictConcaveOn ℝ I S ∧ ∀ t ∈ I, |S t - R t| < ε * (1+t)})) ∨
    ∃ c : Fin (k+1) → ℝ, c ≠ 0 ∧
      (∀ S, Adm I S → 0 ≤ ∫ t in I, (combo η c t * R t ^ (n-1) * w t) * S t) ∧
      (∫ t in I, (combo η c t * R t ^ (n-1) * w t) * R t) = 0 := by
  by_cases hc : 0 ∈ interior (C I n w η k R)
  · left
    obtain ⟨S,a,hf⟩ := frame_exists h hr hc
    intro ε hε
    have hn := path_close h.dom
      (fun j => growth_sub (growth h.dom (hf.adm j)) (growth h.dom hr)) (coeff a) R hε
    have ho := local_open (hf.deriv h hr) hf.coeff_pos hn
    rw [show chart R S a 0 = R from path_zero] at ho
    refine interior_mono ?_ ho
    rintro _ ⟨x,⟨⟨hx,he⟩,hp⟩,rfl⟩
    have hh := hf.strict_chart h.dom hr hx hp
    exact ⟨_,⟨hh.1,hh.2,he⟩,rfl⟩
  exact Or.inr (Var.dual h hr hc)

theorem variation (h : System I n w η k) (hr : Adm I R) (hm : mom I n w (η 0) R = 1) :
    (J I n w η k R ∈ interior (J I n w η k '' {S | Adm I S}) ∧
      ∃ S, Adm I S ∧ StrictConcaveOn ℝ I S ∧ J I n w η k S = J I n w η k R) ∨
    ∃ c : Fin (k+1) → ℝ, c ≠ 0 ∧
      (∀ S, Adm I S → 0 ≤ ∫ t in I, (combo η c t * R t ^ (n-1) * w t) * S t) ∧
      (∫ t in I, (combo η c t * R t ^ (n-1) * w t) * R t) = 0 := by
  -- Normalization is not needed in the stronger local theorem.
  let _ := hm
  apply (variation_strong h hr).imp_left
  intro hh
  have hp := hh 1 one_pos
  obtain ⟨S,⟨hS,hc,_⟩,he⟩ := interior_subset hp
  exact ⟨interior_mono (image_mono (fun _ hs => hs.1)) hp,S,hS,hc,he⟩

end Planar.MT
