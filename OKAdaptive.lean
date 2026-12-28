import OKAffine

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {F L : ℝ → ℝ} {ι : Type*} {l : Filter ι}
open JI
def scoreA (s : ℝ) (f : E → ℝ) := FP.dist s f / Real.sqrt (V.errorV s f)
def family (s u ε : ℝ) (A : E ≃ₗ[ℝ] E) (z : E) :=
  imageDensity A z (lawFn s u (chooseγ s u ε))

theorem exact_family (hs : 0<1+2*s) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ u>0, ∀ (A : E ≃ₗ[ℝ] E) z,
      Law s (family s u ε A z) ∧ V.errorV s (family s u ε A z)=ε ∧
        scoreA s (family s u ε A z)=ratio s u ε := by
  filter_upwards [HB.adjust_ready (by decide) (adm hs)] with ε h
  intro u hu A z
  have hv := vol_pos hu
  have hg : 0≤chooseγ s u ε := (mul_pos hv h.2.1).le
  have hf := (normalized hs hu hg).1
  have hgap : V.errorV s (lawFn s u (chooseγ s u ε))=ε := by
    rw [LB.exact_gap hs hu hg,chooseγ,mul_div_cancel_left₀ _ hv.ne']
    simpa using h.2.2.2
  have he : V.errorV s (family s u ε A z)=ε := by
    rw [family,V.errorV,(preserved A z hf).2]; exact hgap
  exact ⟨image_law A z hf,he,by rw [scoreA,he,family,
    affine_dist A z (by decide) (adm hs) hf];rfl⟩

theorem arbitrary_affine (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    {U ε : ι → ℝ} (hu : ∀ᶠ i in l, 0<U i) (he : Tendsto ε l (𝓝[>] (0:ℝ)))
    (A : ι → E ≃ₗ[ℝ] E) (z : ι → E) :
    Tendsto (fun i => scoreA s (family s (U i) (ε i) (A i) (z i))) l (𝓝 (sharp s F L c)) ↔
      Tendsto U l (𝓝ˢ (Icc (F c/F (-c)) (L (-c)/F c))) := by
  rw [← moving_iff hs hq hp hu he]
  exact tendsto_congr' ((hu.and (he.eventually (exact_family hs))).mono
    fun i h => (h.2 _ h.1 _ _).2.2)

theorem uniform_affine (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hr : sharp s F L c < r) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ u>0, ∀ (A : E ≃ₗ[ℝ] E) z,
      scoreA s (family s u ε A z) < r := by
  filter_upwards [exact_family hs,uniform_upper hs hq hp hr] with ε h₁ h₂
  exact fun u hu A z => (h₁ u hu A z).2.2.trans_lt (h₂ _ hu)

end Planar.OK
