import OWAlignment
import OTResult
import OTRay
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OW
open Dimension ND NP NJ OQ OR OP
variable {n : ℕ} {K : Set (Space n)} {r R a D x : ℝ}
  {U V L W : ℕ → Set (Space n)} {δ A B : ℕ → ℝ} {F : Dir n → ℝ}

variable {m : ℕ} {X : Set (Space (m+2))}
  {S T H Y : ℕ → Set (Space (m+2))} {E : ℝ} {f : Dir (m+2) → ℝ}

theorem inclusion (hn : 0<n) (h : Aligned K U V L δ F)
    (hw : ∀ j, PR.Solid (W j)) (h₁ : ∀ j, volume.real (W j)=1)
    (hW : Near K W) (hx : x∈Ioo (0:ℝ) 1)
    (hα : ∀ j, 0<A j) (hα' : Tendsto A atTop (𝓝 x))
    (hβ : Tendsto B atTop (𝓝 1)) (hD : 0<D)
    (hh : ∀ᶠ j in atTop, B j≤1 ∧ 1-B j≤D*δ j^2 ∧
      ON.segment (U j) (B j • W j) (A j) ⊆ V j) :
    Aligned K U W (halfway U W) (fun j => δ j/A j) F := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hx.1 (sub_pos.mpr hx.2))
  obtain ⟨h₀,h₂⟩ := lt_min_iff.mp ha'
  have hp := (hα'.eventually_const_lt h₀).and
    (hα'.eventually_lt_const (show x<1-a by linarith))
  have hp' : ∀ᶠ j in atTop, a≤A j ∧ A j≤1 :=
    hp.mono (fun j hj => ⟨hj.1.le, hj.2.le.trans (sub_le_self _ ha.le)⟩)
  obtain ⟨r,hr,R,hR,hb,hg⟩ := OT.propagation_rays h.body h.center h.left h.right hw
    h.nearA h.nearB hW ha hp' hβ (hh.mono fun _ hj => hj.2.2)
  refine unit_gap hn h hw h₁ hW hr hR ha hα hα' hx.1 hD ?_ hb hg
  filter_upwards [hp,hβ.eventually_const_lt (show (1:ℝ)/2<1 by norm_num),hh]
    with j hj hj' hj''
  exact ⟨hj.1.le,hj.2.le,hj'.le,hj''.1,hj''.2.1,
    (measureReal_mono hj''.2.2 (h.right j).compact.measure_lt_top.ne).trans_eq (h.unitB j)⟩

end Planar.OW
