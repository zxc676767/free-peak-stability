import LWRoot

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LW
open Dimension ND BL HG

variable {n : ℕ} {r x y d a b t C D : ℝ}
  {A B : Set (Space n)} {w : Space n}

theorem root_weighted (hn : 0<n) (h : JS.QuantitativeBM n) :
    ∃ K>0, ∀ A B : Set (Space n), PR.Solid A → PR.Solid B →
      volume.real A = 1 → volume.real B = 1 →
      ∃ w, ∀ t∈Icc (0:ℝ) 1,
        min t (1-t)*(delta (shell A w 1) B)^2 ≤ K*(rad (JS.mix A B t)-1) := by
  obtain ⟨C,_,hq⟩ := h
  refine ⟨coeff n C,coeff_pos _ _,?_⟩
  intro A B ha hb hv hw
  obtain ⟨w,hd⟩ := hq A B ha hb hv hw
  exact ⟨w,fun _ ht => all_of_mid hn ha hb hv hw (delta_nn _ _)
    (bound_two ha hb hv hw w) hd ht⟩

/-- One common translation works for every mixing weight, including
the endpoints. -/
theorem weighted (hn : 0<n) (h : JS.QuantitativeBM n) :
    ∃ K>0, ∀ A B : Set (Space n), PR.Solid A → PR.Solid B →
      volume.real A = 1 → volume.real B = 1 →
      ∃ w, ∀ t∈Icc (0:ℝ) 1, min t (1-t)*(delta (shell A w 1) B)^2 ≤
        K*(volume.real (JS.mix A B t)-1) := by
  obtain ⟨K,hK,hq⟩ := root_weighted hn h
  refine ⟨K,hK,?_⟩
  intro A B ha hb hv hw
  obtain ⟨w,hd⟩ := hq A B ha hb hv hw
  refine ⟨w,fun t ht => (hd t ht).trans (mul_le_mul_of_nonneg_left ?_ hK.le)⟩
  exact sub_le_sub ((le_self_pow₀ (mid_one hn ha hb hv hw ht) hn.ne').trans_eq
    (rad_pow _ hn)) le_rfl

end Planar.LW
