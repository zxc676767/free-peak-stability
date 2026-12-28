import BEIFixed
import BEICompact
import BEHResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEI
open Dimension NI ND NP NJ ON OQ
variable {m : ℕ} {K A X : Set (Space (m+2))} {M τ t R : ℝ}
  {U V : ℕ → Set (Space (m+2))}

/-- A moving unit-volume base is allowed. The alignment is chosen for
the whole sequence. -/
theorem align (hk : PR.Solid K) (hu : ∀ j, PR.Solid (U j))
    (hv : ∀ j, PR.Solid (V j)) (ha : Near K U) (h₁ : ∀ j, volume.real (U j)=1)
    (h₀ : ∀ j, 0∈V j)
    (hw : Tendsto (fun j => volume.real (V j)) atTop (𝓝 1))
    (hz : Tendsto (fun j => BEM.lin (U j) (V j)/((m+2:ℕ):ℝ)) atTop (𝓝 1)) :
    ∃ p : ℕ → Space (m+2), Near K (fun j => NJ.center (V j) (p j)) := by
  obtain ⟨R,hR⟩ := control hk hu hv ha h₁ h₀ hz
  have hK : volume.real K=1 := tendsto_nhds_unique (ha.mass hk hu)
    (tendsto_const_nhds.congr (fun j => (h₁ j).symm))
  choose p hp using fun j => close K (V j) (by positivity : 0<1/((j:ℝ)+1))
  refine ⟨p,?_⟩
  unfold Near
  apply tendsto_of_subseq_tendsto
  intro q hq
  obtain ⟨φ,X,hφ,hx,_,hX,hn,_⟩ := MD.compactness (C:=V ∘ q) (R:=R)
    (fun j => hv (q j)) (fun j => hR (q j)) (hw.comp hq)
  have hℓ := hq.comp hφ.tendsto_atTop
  unfold Near at ha
  have hlim := first_limit (U:=U ∘ (q ∘ φ)) (V:=V ∘ (q ∘ φ)) hk hx
    (fun _ => hu _) (fun _ => hv _) (ha.comp hℓ) hn
  obtain ⟨z,he⟩ := equality hk hK hx hX (tendsto_nhds_unique hlim (hz.comp hℓ))
  have hd : Tendsto (fun j => hausdorffDist K (center (V (q (φ j))) z)) atTop (𝓝 0) := by
    rw [←he]
    simp only [center_eq,hausdorffDist_image (isometry_add_left _)]
    exact hn
  refine ⟨φ,squeeze_zero (fun _ => hausdorffDist_nonneg) (fun j => hp (q (φ j)) z) ?_⟩
  simpa only [zero_add] using hd.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hℓ)

end Planar.BEI
