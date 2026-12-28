import BAPSection
import BDDBase
import HGHom

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDH
open Dimension HG
variable {n : ℕ} {r u A B : ℝ}

theorem cancel (hr : 0<r) (K P : Set (Space (n+1))) (x : Space (n+1)) (u d : ℝ) :
    BL.shell (BAP.pull K P u d r x) (d • x) r = u • K + d • P := by
  ext y
  rw [BL.shell_iff hr]
  change (r • (r⁻¹ • (y-d • x)) + d • x ∈ u • K + d • P) ↔ _
  rw [smul_inv_smul₀ hr.ne',sub_add_cancel]

theorem directed_triangle {X Y : Set (Space n)} (Z : Set (Space n))
    (hx : IsCompact X) (hy : IsCompact Y) :
    volume.real (X \ Z) ≤ volume.real (X \ Y) + volume.real (Y \ Z) := by
  have hs : (X \ Y) ∪ (Y \ Z) ⊆ X ∪ Y := union_subset_union diff_subset diff_subset
  refine (measureReal_mono ?_
    (measure_ne_top_of_subset hs (hx.union hy).measure_lt_top.ne)).trans
      (measureReal_union_le _ _)
  intro x h
  by_cases he : x∈Y
  · exact Or.inr ⟨he,h.2⟩
  exact Or.inl ⟨h.1,he⟩

theorem stability {X Y Z : Set (Space n)}
    (hx : IsCompact X) (hy : IsCompact Y) (hz : IsCompact Z) :
    |volume.real (X \ Z) - volume.real (Y \ Z)| ≤ delta X Y ∧
    |volume.real (Z \ X) - volume.real (Z \ Y)| ≤ delta X Y := by
  have h₁ := directed_triangle Z hx hy
  have h₂ := directed_triangle Z hy hx
  have h₃ := directed_triangle X hz hy
  have h₄ := directed_triangle Y hz hx
  have h₅ : 0 ≤ volume.real (X \ Y) := measureReal_nonneg
  have h₆ : 0 ≤ volume.real (Y \ X) := measureReal_nonneg
  rw [delta,abs_le,abs_le]
  exact ⟨⟨by linarith only [h₂,h₅],by linarith only [h₁,h₆]⟩,
    ⟨by linarith only [h₄,h₆],by linarith only [h₃,h₅]⟩⟩

theorem replace {f g e : ℝ → ℝ}
    (he : Tendsto (fun d => e d/d) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hf : Tendsto (fun d => f d/d) (𝓝[>] (0:ℝ)) (𝓝 A))
    (hg : ∀ᶠ d in 𝓝[>] (0:ℝ), |g d-f d| ≤ e d) :
    Tendsto (fun d => g d/d) (𝓝[>] (0:ℝ)) (𝓝 A) := by
  have h₁ := hf.sub he
  have h₂ := hf.add he
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,hg] with d hd h
    change 0<d at hd
    rw [← sub_div,div_le_div_iff_of_pos_right hd]
    linarith only [(abs_le.mp h).1]
  filter_upwards [self_mem_nhdsWithin,hg] with d hd h
  change 0<d at hd
  rw [← add_div,div_le_div_iff_of_pos_right hd]
  linarith only [(abs_le.mp h).2]

end Planar.BDH
