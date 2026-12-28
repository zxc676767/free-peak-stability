import LPTwist

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

open Dimension KL.Plane
variable {K P J B T : Set (Space 2)} {R p k g : ℝ}

theorem self_summand (hK : LH.Body K) : LH.Summand K K 1 := by
  refine ⟨_,hK.smul 0,fun B hB => ?_⟩
  rw [LH.symm B ((0:ℝ) • K),LH.smul hK (LH.body hB) le_rfl,zero_mul,add_zero,one_mul]

theorem self_length (hK : LH.Body K) (hv : volume.real K=1) : LH.length K K = 0 := by
  rw [LH.length,LH.diagonal hK,hv,one_pow,sub_self,Real.sqrt_zero]

theorem signed_bound {t b ε : ℝ} (hd : 0<t) (hp : 0≤p)
    {e : E ≃L[ℝ] Space 2} (M : Data μ) {β : Ω → ℝ}
    (hK : LH.Body K) (hB : LH.Body B) (hs : M.surface e K)
    (h : Weight μ (fun ω => p-β ω) R) (ht : M.test e (fun ω => p-β ω) P)
    (hz : (∫ ω, β ω * M.obs (e ⁻¹' K) ω ∂μ) = 0)
    (h₁ : LH.deviation B K K/t ≤ ε)
    (h₂ : LH.deviation B K P/t ≤ b) :
    |∫ ω, β ω * M.obs (e ⁻¹' B) ω ∂μ| / (2*t) ≤ b+p*ε := by
  have hk := M.pairing hK hs h ht
  rw [hz,zero_div] at hk
  have hb := M.pairing hB hs h ht
  rw [div_le_iff₀ hd,LH.deviation,abs_le] at h₁ h₂
  rw [div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith only [hk,hb,h₂.1,h₂.2,
    mul_le_mul_of_nonneg_left h₁.1 hp,mul_le_mul_of_nonneg_left h₁.2 hp]

end Planar.LP
