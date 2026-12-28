import MAResult
import MCParts

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem weak_pair {G : ℕ → Space n → H} {u : Lp H 2 (volume : Measure (Space n))}
    {U : ℕ → Set (Space n)}
    (hw : ∀ z : Lp H 2 (volume : Measure (Space n)), Tendsto (fun j =>
      ∫ x in U j, ⟪G j x,z x⟫) atTop (𝓝 (∫ x, ⟪u x,z x⟫)))
    {φ : Space n → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hz : ∀ᶠ j in atTop, ∀ x∉U j, φ x = 0) (a : H) :
    Tendsto (fun j => ∫ x, ⟪G j x,a⟫*φ x) atTop (𝓝 (∫ x, ⟪u x,a⟫*φ x)) := by
  let f := fun x => φ x • a
  have hm : MemLp f 2 (volume : Measure (Space n)) :=
    (hc.smul continuous_const).memLp_of_hasCompactSupport
      (hk.smul_right (f':=fun _ => a))
  let v := hm.toLp f
  have hv : v =ᵐ[volume] f := hm.coeFn_toLp
  have he : (∫ x, ⟪u x,v x⟫) = ∫ x, ⟪u x,a⟫*φ x := by
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]
    exact (real_inner_smul_right _ _ _).trans (mul_comm _ _)
  rw [← he]
  refine (hw v).congr' ?_
  filter_upwards [hz] with j hj
  refine (integral_congr_ae (μ:=volume.restrict (U j)) (g:=fun x => ⟪G j x,a⟫*φ x)
    ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hj x hx,mul_zero]))
  filter_upwards [ae_restrict_of_ae (s:=U j) hv] with x hx
  rw [hx]
  exact (real_inner_smul_right _ _ _).trans (mul_comm _ _)

def probe (i : Fin n) (a : Space n) : Mat n :=
  (WithLp.equiv 2 (Fin n → Space n)).symm (fun j => if j=i then a else 0)

theorem probe_apply (i : Fin n) (a : Space n) (T : Mat n) :
    ⟪T,probe i a⟫ = ⟪T i,a⟫ := by
  rw [PiLp.inner_apply,Finset.sum_eq_single i]
  · simp [probe]
  · intro j _ hj
    simp [probe,hj]
  simp

theorem Transport.scaled_lip (h : Transport A C X Y) (w : Space n) (δ : ℝ) :
    LipschitzWith (‖δ⁻¹‖₊ * (2+1+0)) (scaled X w δ) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rw [scaled,scaled,← smul_sub,norm_smul,NNReal.coe_mul,coe_nnnorm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (lipschitzWith_iff_norm_sub_le.mp (h.lip w) x y)
    (norm_nonneg _)

end Planar.LV

