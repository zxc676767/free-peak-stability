import ODSweep
import NLGraph
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}
open JS LP OA
variable {X Y : ℕ → Set (Space 2)} {U : Dual 2 → ℝ} {u : ℕ → Space 2}
  {r : ℕ → ℝ} {t : ℝ} {z : Space 2}

def actual (X Y : Set (Space 2)) (u z : Space 2) (t : ℝ) :=
  {x | ∀ p : Dual 2, p (x+z+(2*t-1) • u) ≤ t*supVal X p+(1-t)*supVal Y p}

theorem actual_slice {X Y : Set (Space 2)} {u : Space 2} {d : ℝ}
    (hx : PR.Solid X) (hy : PR.Solid Y) (hc : PR.Solid (mix X Y (1/2)))
    (hz : z∈interior (mix X Y (1/2))) (hd : 0<d) (t : ℝ) :
    actual X Y u z t=slice (prof hc hz) d (fun p => (2*t-1)*pairChange X Y u d p) := by
  have he : (prof hc hz).body=move z (mix X Y (1/2)) := by
    change center _ _=_
    rw [center_eq,move]
    simp only [sub_eq_add_neg,add_comm (-z)]
  ext x
  refine forall_congr' fun p => ?_
  have hm := sup_midpoint hx hy hc rfl p
  change p (x+z+(2*t-1) • u) ≤ _ ↔ p x ≤ supVal (prof hc hz).body p+d*((2*t-1)*pairChange X Y u d p)
  rw [he,OC.shifted hc,map_add,map_add,map_smul,smul_eq_mul,pairChange]
  have eq : d*((2*t-1)*((supVal X p-p u-(supVal Y p+p u))/(2*d))) =
      (2*t-1)*(supVal X p-p u-(supVal Y p+p u))/2 := by field_simp; ring
  rw [eq]
  constructor <;> intro h <;> linarith only [h,hm]

theorem sweep_read (hx : ∀ j, PR.Solid (X j)) (hy : ∀ j, PR.Solid (Y j))
    (ht : Tracks X Y u δ id U) (hr : Tendsto r atTop (𝓝 t)) :
    Sweep (read X Y u δ r) (fun p => (2*t-1)*U p) := by
  refine ⟨?_,?_,follows ht hr⟩
  · intro j
    have ha := sup_cont (hx j).compact
    have hb := sup_cont (hy j).compact
    unfold read pairChange
    fun_prop
  intro j p x hx'
  rw [read,read,OC.pair_smul (hx j) (hy j) p hx']
  ring

end Planar.OD
