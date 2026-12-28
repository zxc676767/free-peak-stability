import LTDelta
import LTAffine

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.LT
open Dimension
variable {n : ℕ} {A B C : Set (Space n)}

open BL

theorem one_sided (hN : Normalize n) (hC : Compare n) :
    ∃ K>0, ∀ A B : Set (Space n), PR.Solid A → PR.Solid B →
    volume.real A=1 → volume.real B=1 →
    1≤volume.real (JS.mix A B (1/2)) → volume.real (JS.mix A B (1/2)) ≤ 2 →
    ∃ w, volume.real (JS.mix A B (1/2) \ shell A w 1) ≤
      K*Real.sqrt (volume.real (JS.mix A B (1/2))-1) := by
  obtain ⟨r,hr,R,hR,h⟩ := hN
  obtain ⟨K,hK,hk⟩ := hC r hr R hR
  refine ⟨K,hK,?_⟩
  intro A B ha hb hA hB h₁ h₂
  obtain ⟨e,he,z,hz,ht⟩ := h _ (mix_solid ha hb h₁) h₁ h₂
  have h' := hk _ _ (solid_aff he z ha) (solid_aff he z hb)
    ((volume_aff he z A).trans hA) ((volume_aff he z B).trans hB)
  simp only [mix_aff,volume_aff he] at h'
  obtain ⟨w,hw⟩ := h' h₁ h₂ hz ht
  rw [transfer he z w] at hw
  exact ⟨_,hw⟩

theorem qbm (hn : 0<n) (hN : Normalize n) (hC : Compare n) :
    JS.QuantitativeBM n := by
  obtain ⟨K,hK,hk⟩ := one_sided hN hC
  refine ⟨max 2 (4*K),by positivity,?_⟩
  intro A B ha hb hA hB
  have h₁ := JS.mix_lb hn ha hb hA hB (r:=1/2) (by constructor <;> norm_num)
  rcases le_total (volume.real (JS.mix A B (1/2))) 2 with h₂|h₂
  · obtain ⟨u,hu⟩ := hk A B ha hb hA hB h₁ h₂
    have h' := hk B A hb ha hB hA
    rw [mix_comm B A] at h'
    obtain ⟨v,hv⟩ := h' h₁ h₂
    refine ⟨-v+u,?_⟩
    have hc := (mix_solid ha hb h₁).compact
    refine (compare_pair ha hb hc hA hB h₁ u v).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    linarith only [hu,hv]
  refine ⟨0,?_⟩
  rw [show shell A 0 1 = A by simp [shell]]
  have hs : 1 ≤ Real.sqrt (volume.real (JS.mix A B (1/2))-1) :=
    Real.le_sqrt_of_sq_le (by linarith only [h₂])
  exact (delta_cap ha hb hA hB).trans
    ((le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) hs))

end Planar.LT

