import VCCombine

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.V.Cmp
open BP Ref ND Dimension CX BL
variable {n : ℕ} {s c m x y t z a b d u v r K : ℝ} {f g : Space n → ℝ}
  {D F G P Q : ℝ → ℝ}


theorem profile_estimates (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hf : Law s f) (hc : 0 ≤ c) (he : mean f = avg n (BP.high s c)) :
    (∀ x > 0, V.lift f x - flat n s c x ≤ boundC n s * loss n s c) ∧
    (∃ a b : ℝ, a ≤ b ∧
      (∫ x in Ioi (0:ℝ), |(x-a)*(x-b)*(V.lift f x - flat n s c x)|) =
        errorV s f - gap n s c) ∧
    V.tv (V.lift f) (flat n s c)^3 ≤
      128*(boundC n s)^2 * loss n s c^2 * (errorV s f - gap n s c) := by
  obtain ⟨g,hg,_,hp,hm,hv⟩ := BL.realize hn hs zero_lt_one (high_arc s hc)
  have hh := combined hn hs hf hg hc hp (he.trans hm.symm)
  have hflat := flat_law hg hn hp
  have h₁ : TS.deficit n s f = loss n s c := by rw [TS.deficit,loss,he]
  have h₂ : variance g - variance f = errorV s f - gap n s c := by rw [hv,errorV,gap];ring
  have h₃ : V.tv (V.lift f) (V.lift g) = V.tv (V.lift f) (flat n s c) := by
    unfold V.tv
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [hflat hx]
  rw [h₁,h₂,h₃] at hh
  obtain ⟨h₄,⟨a,b,ha,hq⟩,h₅⟩ := hh
  refine ⟨fun x hx => ?_,⟨a,b,ha,?_⟩,h₅⟩
  · rw [← hflat (show x ∈ Ioi (0:ℝ) from hx)]
    exact h₄ x hx
  rw [← hq]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [hflat hx]

end Planar.V.Cmp

namespace Planar.V
open BP ND Dimension
variable {n : ℕ} {s : ℝ}

/-- The comparison estimate holds on the full matched family. -/
theorem comparison_all (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Space n → ℝ) (c : ℝ), Law s f → 0 < c →
      BL.mean f = avg n (high s c) →
      tv (lift f) (flat n s c)^3 ≤ C * loss n s c ^ 2 * (errorV s f - gap n s c) := by
  have hp := Cmp.boundC_pos hn hs
  exact ⟨128*(Cmp.boundC n s)^2,by positivity,
    fun _ _ hf hc he => (Cmp.profile_estimates hn hs hf hc.le he).2.2⟩

end Planar.V
