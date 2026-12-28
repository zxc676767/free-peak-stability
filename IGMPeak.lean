import IGMCompare
import ICWResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IGM
open Dimension ND NP NJ OP OQ BL HG QC YH IDE
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {s b c : ℝ} {x : Space n} {C D : Set (Dir n)}
variable {p u v : Space n}
open ICW

def peak (s : ℝ) (K : Set (Space n)) (F : Dir n → ℝ) (p : Space n) :=
  joint s K F (supportMask K p)

variable [Nontrivial (Space n)]

theorem representative (h : Motion K S H d F) (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hC : MeasurableSet C) (he : C =ᵐ[σ n] ICW.contact K p) :
    joint s K F C = peak s K F p := by
  have he' := he.trans (contact_mask h.body h.interior p)
  have hm := (mask_compact h.interior h.body p).measurableSet
  exact le_antisymm (compare h hn hs hC hm he'.le).1 (compare h hn hs hm hC he'.symm.le).1

theorem premium (h : Motion K S H d F) (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (p : Space n) :
    YJ.joint s K F ≤ peak s K F p ∧ (YJ.joint s K F = peak s K F p ↔
    ∃ b x, YJ.fitScore s K F b x = YJ.joint s K F ∧
      ∀ᵐ ω ∂(σ n).restrict (ICW.contact K p), 0≤YJ.residual K F b x ω) := by
  rw [Measure.restrict_congr_set (contact_mask h.body h.interior p)]
  exact premium_iff h hn hs (mask_compact h.interior h.body p).measurableSet

theorem inside (h : Motion K S H d F) (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hp : p∈interior K) :
    YJ.joint s K F = peak s K F p := by
  obtain ⟨b,x,hb⟩ := YJ.attained h hs
  refine (premium h hn hs p).2.mpr ⟨b,x,hb,?_⟩
  simp [contact_interior hp]

theorem dominates (h : Motion K S H d F) (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (he : ICW.contact K p ⊆ ICW.contact K u) :
    peak s K F p ≤ peak s K F u := by
  refine (compare h hn hs (mask_compact h.interior h.body p).measurableSet
    (mask_compact h.interior h.body u).measurableSet ?_).1
  filter_upwards [mask_ae h.body h.interior] with ω hw
  exact fun hω => (hw u).mp (he ((hw p).mpr hω))

theorem extreme (h : Motion K S H d F) (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hp : p∈K) :
    ∃ x ∈ K.extremePoints ℝ, peak s K F p ≤ peak s K F x := by
  obtain ⟨x,hx,he⟩ := extreme_contact h.body.compact hp
  exact ⟨x,hx,dominates h hn hs he⟩

end Planar.IGM