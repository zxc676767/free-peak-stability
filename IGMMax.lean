import IGMPeak
import ICWUpper
import IDEQuant
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IGM
open Dimension ND NP NJ OP OQ BL HG QC YH IDE
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {s b c : ℝ} {x : Space n} {C D : Set (Dir n)}
variable {p u v : Space n}
open ICW

variable [Nontrivial (Space n)]

theorem upper (h : Motion K S H d F) (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    UpperSemicontinuous (peak s K F) := by
  intro p y hy
  have hm (x) := (mask_compact h.interior h.body x).measurableSet
  obtain ⟨b,x,hx⟩ := attained h hn hs (hm p)
  obtain ⟨M,hM,hc⟩ := star_cap hn hs
  let ε := (y-peak s K F p)/M/2
  have he : 0<ε := half_pos (div_pos (sub_pos.mpr hy) hM)
  have hr := YJ.residual_int h b x
  have h₀ := mass_usc h.body h.interior hr p _ (lt_add_of_pos_right _ he)
  filter_upwards [h₀] with u hu
  refine lt_of_le_of_lt (joint_le h hn hs (hm u) b x)
    (lt_of_le_of_lt (IDE.modulus hn hs he.le hc hr (hm u) (hm p) hu.le) ?_)
  change fit s K F (supportMask K p) b x + ε*M < y
  have hw : ε*M=(y-peak s K F p)/2 := by unfold ε; field_simp; ring
  rw [hw,hx]
  change peak s K F p + (y-peak s K F p)/2 < y
  linarith only [hy]

theorem worst (h : Motion K S H d F) (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ p ∈ K.extremePoints ℝ, ∀ u ∈ K, peak s K F u ≤ peak s K F p := by
  obtain ⟨u,hu,he⟩ := usc_max h.body.compact ⟨0,interior_subset h.interior⟩ (upper h hn hs)
  obtain ⟨p,hp,hg⟩ := extreme h hn hs hu
  exact ⟨p,hp,fun x hx => (he x hx).trans hg⟩

end Planar.IGM