import TCDispersion

/-! The cut supremum is finite and bounds the whole class of antitone likelihood ratios. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {f g X w l : ℝ → ℝ} {a c t u x y z C : ℝ} {n : ℕ}

namespace Model
variable (h : Model I n w l)
include h

theorem cutRatio_bound (hz : z ∈ I) :
    cutRatio I n w l z ≤ 2 / dispersion I n w l := by
  let H := headMass I n w z
  let L := tailCost I n w l z
  let B := referenceMean I n w l
  have h₀ : 0 ≤ H := (h.headMass_pos hz).le
  have h₁ : 0 ≤ 1-H := sub_nonneg.mpr (h.headMass_lt_one hz).le
  have h₂ : 0 ≤ L := (h.cost_pos hz).le
  have hm := mul_le_mul_of_nonneg_right (h.dispersion_le hz) (mul_nonneg h₀ h₁)
  rw [cutRatio,div_le_div_iff₀ (h.cost_pos hz) h.dispersion_pos,mul_comm _ (dispersion I n w l)]
  refine hm.trans ?_
  change (2*L+2*|l z-B|)*(H*(1-H)) ≤ 2*L
  rcases le_total (l z) B with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he),neg_sub]
    have ha : (B-l z)*H ≤ L := h.cost_below hz
    linarith only [mul_le_mul_of_nonneg_right ha h₁,mul_nonneg (sq_nonneg H) h₂]
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  have ha : (l z-B)*(1-H) ≤ L := h.cost_above hz
  linarith only [mul_le_mul_of_nonneg_right ha h₀,mul_nonneg (sq_nonneg (1-H)) h₂]

theorem cuts_bdd : BddAbove (cutRatio I n w l '' I) := by
  refine ⟨2 / dispersion I n w l,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact h.cutRatio_bound hz

theorem cut_le_sup (hz : z ∈ I) :
    headMass I n w z * (1-headMass I n w z) ≤
      sSup (cutRatio I n w l '' I) * tailCost I n w l z :=
  (div_le_iff₀ (h.cost_pos hz)).mp
    (le_csSup h.cuts_bdd (mem_image_of_mem _ hz))

theorem ratio_le_sup (hx : Fit I n X) (hm : mass I w X = 1)
    (hn : ∀ t ∈ I, 0 ≤ X t) (hd : AntitoneOn (fun t => X t / T I n w t) I) :
    D I n w X ≤ sSup (cutRatio I n w l '' I) * d I n w l X :=
  h.ratio_cut hx hm hn hd (fun _ hz => h.cut_le_sup hz)

theorem quotient_le_sup (ha : a ∈ insert 0 I) :
    quotient I n w l a ≤ sSup (cutRatio I n w l '' I) :=
  h.quotient_cut ha (fun _ hz => h.cut_le_sup hz)

end Model

end Planar.TF

