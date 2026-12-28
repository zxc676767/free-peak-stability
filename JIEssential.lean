import PRIdentify
import CXRigid
import BLModel
import Mathlib.MeasureTheory.Function.EssSup

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.JI
open Dimension ND BL
variable {n : ℕ} {s a b c m k v : ℝ} {f g : Space n → ℝ}

/-- The ordinary peak is also the essential peak, even when the top
level itself has zero volume. -/
theorem essential (hf : Law s f) : essSup f volume = M f := by
  rw [essSup_eq_sInf]
  apply IsLeast.csInf_eq
  constructor
  · change volume {x | M f < f x} = 0
    simp [not_lt.mpr (hf.M_eq.2 _)]
  intro t ht
  change volume {x | t < f x} = 0 at ht
  have hl (y : ℝ) (hy : 0 < y) : M f * Real.exp (-y) ≤ t := by
    by_contra! h
    have hh : volume (level f y) = 0 := measure_mono_null (fun _ hx => h.trans_le hx) ht
    exact (hf.vol_pos hy).ne' (by simp [Measure.real,hh])
  have he : Tendsto (fun y : ℝ => M f * Real.exp (-y)) (𝓝[>] 0) (𝓝 (M f)) := by
    simpa using ((show Continuous (fun y : ℝ => M f * Real.exp (-y)) from by fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  exact le_of_tendsto he (eventually_mem_nhdsWithin.mono hl)

variable {r : ℝ}

theorem level_subset (hf : Law s f) (hg : Law r g) (he : f =ᵐ[volume] g)
    (t : ℝ) (ht : 0 < t) : level f t ⊆ level g t := by
  have hm := (essential hf).symm.trans ((essSup_congr_ae he).trans (essential hg))
  have ha : level f t =ᵐ[volume] (level f t ∩ level g t : Set (Space n)) := by
    filter_upwards [he] with x hx
    apply propext
    change x ∈ level f t ↔ x ∈ level f t ∩ level g t
    simp [level,hm,hx]
  have hc := (hf.level_compact t).inter (hg.level_compact t)
  have hi := hf.level_eq ht hc inter_subset_left (le_of_eq (congrArg ENNReal.toReal (measure_congr ha)))
  exact hi.subset.trans inter_subset_right

/-- Almost-everywhere equality identifies the chosen closed representatives
everywhere, including all boundary points and all modes. -/
theorem identify_ae (hf : Law s f) (hg : Law r g) : f =ᵐ[volume] g ↔ f = g := by
  refine ⟨fun he => PR.identify hf hg fun t ht => Subset.antisymm
    (level_subset hf hg he t ht) (level_subset hg hf he.symm t ht),?_⟩
  rintro rfl
  exact EventuallyEq.rfl

end Planar.JI
