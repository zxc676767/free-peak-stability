import ODVertex
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

open JS LU JGTV ND Ref LK LP NA
variable {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}

variable {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}


theorem change_area {r : ℝ} (hr : 0<r) (he : MeasurePreserving e volume volume)
    (z : Space 2) (D H : Set (Space 2)) :
    let g := fun x => r • e.symm (x+z)
    cost volume (g '' D) (g '' H) = r^2*cost volume D H := by
  intro g
  let Φ := fun x => |LD.bit (g '' D) x-LD.bit (g '' H) x|
  have hg : Function.Injective g := by
    intro x y h
    have hh : e.symm (x+z)=e.symm (y+z) := smul_right_injective _ hr.ne' h
    exact add_right_cancel (e.symm.injective hh)
  have hb (A : Set (Space 2)) (x : Space 2) : LD.bit (g '' A) (g x)=LD.bit A x := by
    by_cases hx : x∈A <;> simp [LD.bit,hg.mem_set_image,hx]
  have h₁ := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space 2)) Φ r (hR:=hr.le)
  rw [smul_eq_mul,show Module.finrank ℝ (Space 2)=2 by simp [Space]] at h₁
  have h₂ := he.integral_comp e.toHomeomorph.measurableEmbedding (fun x => Φ (r • e.symm x))
  simp only [Function.comp_apply,e.symm_apply_apply] at h₂
  have hi : cost volume D H=(r^2)⁻¹ * cost volume (g '' D) (g '' H) := by
    change _=(r^2)⁻¹ * ∫ x, Φ x
    rw [← h₁,h₂,← integral_add_right_eq_self (fun x => Φ (r • e.symm x)) z]
    apply integral_congr_ae
    filter_upwards with x
    change _=|LD.bit (g '' D) (g x)-LD.bit (g '' H) (g x)|
    rw [hb,hb]
  rw [hi,mul_inv_cancel_left₀ (pow_pos hr 2).ne']

theorem undo_cost (he : MeasurePreserving e volume volume) (o b z : Space 2)
    (hp : 0<factor s u v f₀ y) (D H : Set (Space 2)) :
    cost volume (undo s u v f₀ e o b z y D) (undo s u v f₀ e o b z y H) =
      (factor s u v f₀ y)^2*cost volume D H := by
  simp only [undo,add_sub_assoc]
  exact change_area hp he _ D H

end Planar.OD
