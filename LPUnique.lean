import LHFinite
import KLSharp

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

open Dimension KL.Plane
variable {K P J B T : Set (Space 2)} {R p k g : ℝ}

/-- Equality of all mixed tests determines a positive-area body up to translation. -/
theorem translate_of_mixed (hK : LH.Body K) (hT : LH.Body T) (hv : volume.real K = 1)
    (hr : 0 < R) (hm : ∀ A, LH.Body A → Plane.mixed A T = R * Plane.mixed A K) :
    ∃ z, T = (fun x => z + x) '' (R • K) := by
  let D := R⁻¹ • T
  have hD : LH.Body D := hT.smul _
  have he (A) (hA : LH.Body A) : Plane.mixed D A = Plane.mixed A K := by
    unfold D
    rw [LH.smul hT hA (inv_pos.mpr hr).le,LH.symm T A,hm A hA,
      inv_mul_cancel_left₀ hr.ne']
  have hk : Plane.mixed K D = 1 := by rw [LH.symm,he _ hK,LH.diagonal hK,hv]
  have hd : volume.real D = 1 := by
    rw [← LH.diagonal hD,he _ hD,he _ hK,LH.diagonal hK,hv]
  have hk' : PR.Solid K := ⟨hK.compact,hK.convex,by rw [hv];norm_num⟩
  have hd' : PR.Solid D := ⟨hD.compact,hD.convex,by rw [hd];norm_num⟩
  obtain ⟨z,hz⟩ := (mixed_eq_iff hk' hd' hv hd).mp hk
  refine ⟨R • z,?_⟩
  have h₁ : R • D = T := smul_inv_smul₀ hr.ne' _
  rw [← h₁,hz]
  ext x
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨R • a,Set.smul_mem_smul_set ha,by simp [smul_add,add_comm]⟩
  rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
  exact ⟨a+z,⟨a,ha,rfl⟩,by simp [smul_add,add_comm]⟩

end Planar.LP
