import OCShift
import LHUpper
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OC
open Dimension NP KG KL.Plane OA
variable {A B C P K : Set (Space 2)} {e : E ≃L[ℝ] Space 2}
  {δ R : ℝ} {w : Space 2} {p : Dual 2}
open ND JS LU LK JGTV
variable {s u v : ℝ} {F : ℕ → Space 2 → ℝ} {m : ℕ → LH.Map₂}
  {Z : ℕ → Space 2}

theorem invariant (A P : Set (Space 2)) (z : Space 2) (l : LH.Map₂) :
    mixed (LT.aff l z '' A) P = mixed (l '' A) P := by
  have h : LT.aff l z '' A=LP.move (-z) (l '' A) := by
    rw [LP.move,image_image]
    simp only [LT.aff,sub_eq_add_neg,neg_neg,add_comm _ z]
  rw [h,LH.symm,LP.move_mixed,LH.symm P]

theorem identify (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) (Z : ℕ → Space 2) (m : ℕ → LH.Map₂)
    (hm : ∀ i, MeasurePreserving (m i) volume volume) :
    ∀ᶠ i in atTop, ∀ P, LH.Body P → ∀ t, t=u ∨ t=v →
      mixed (H s u v (F i) 0 t) (m i ⁻¹' P) =
        mixed (normalized (F i) t (m i) (Z i)) P := by
  filter_upwards [hf.eventually (near_data 2 s),hf.eventually (near_cross (by decide) hs h)]
    with i hi hk
  intro P hP t ht
  obtain ⟨hl,hr⟩ := H_unit hi.1 (by decide) h.lo h.hi hk.1 0
  have h₀ : 0<t ∧ volume.real (H s u v (F i) 0 t)=1 := by
    rcases ht with rfl|rfl
    · exact ⟨h.lo,hl⟩
    exact ⟨h.lo.trans h.hi,hr⟩
  have hc : PR.Solid (H s u v (F i) 0 t) := HG.body_solid hi.1 (scale_pos hi.1 hk.1) hk.2.1 0 (MT.T_mem s h₀.1)
  rw [LH.mixed_pull (hm i) hc.compact hP.compact,
    LK.body_eq (by decide) hi.1 h₀.1 hk.1 hk.2.1 h₀.2,normalized,invariant]

end Planar.OC
